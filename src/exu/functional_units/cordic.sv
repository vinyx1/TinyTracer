`default_nettype wire

module cordic #(
    parameter int ITER=tinytracer_pkg::WLEN
) (
    input  logic        clk,
    input  logic        rst_n,

    fu_if.server        fu
);

localparam logic [1:0] OP_DIV = 2'b00, OP_SQRT = 2'b01,
                       OP_COS = 2'b10, OP_MAG = 2'b11;

localparam [79:0] ATAN_LUT = {
    16'h03FF,
    16'h07F5,
    16'h0FAE,
    16'h1DAC,
    16'h3244
};
localparam [19:0] SQRT_C = 20'h10000;  // 0.25

parameter   IDLE = 3'b000,
            NORMALIZE = 3'b011,
            LOOP = 3'b010,
            REVERT = 3'b110,
            POSTSCALE = 3'b100;

reg [2:0] current_state, next_state;
reg [4:0] j;
reg [4:0] iteration;
reg signed [19:0] x, y;
reg signed [19:0] x_next, y_next;
reg signed [15:0] z, z_next;
reg signed [19:0] negative_x, negative_y;
reg signed [19:0] y_shifted;
reg x_subtract, y_subtract;
reg z_subtract;
reg [15:0] one_shifted;
reg [15:0] z_sum;
reg repeated;
wire start;
reg [3:0] k, shift_base, div_amt;
reg [4:0] shift_next, shift_q;
reg div_sat;
reg [3:0] sqrt_amt;
reg shift_right_next, shift_right_q;
reg tooBig;
reg signed [19:0] ym, xp;
reg [19:0] sh_in, sh_pre, sh_out;
reg [20:0] sh_r;
reg [4:0] sh_amt;
reg sh_left;
reg [4:0] delta;
reg signed [25:0] y_sum, y_a, y_b;
reg signed [24:0] x_sum, x_a, x_b;
reg signed [34:0] neg15x, neg19x, neg623x, postscale_product;
reg [15:0] postscale_result;
reg angle_shift;
reg angle_shift_q;
reg [1:0] opcode;
reg format;

assign fu.req_ready = (current_state == IDLE);
assign start = fu.req_valid && fu.req_ready;

always @(posedge clk or negedge rst_n) begin
    if (!rst_n) begin
        current_state <= IDLE;
        x <= '0;
        y <= '0;
        z <= '0;
        shift_q <= 5'b0;
        shift_right_q <= 1'b0;
        angle_shift_q <= 1'b0;
        opcode <= 2'b0;
        format <= 1'b0;
        repeated <= 1'b0;
        j <= 5'b0;
    end else begin
        current_state <= next_state;

        x <= x_next;
        y <= y_next;
        z <= z_next;
        shift_q <= shift_next;
        shift_right_q <= shift_right_next;

        if (current_state == NORMALIZE)
            angle_shift_q <= angle_shift;

        if (current_state == IDLE && start) begin
            opcode <= fu.req_opcode[1:0];
            format <= fu.req_fmt;
            repeated <= 1'b0;
            j <= {4'b0, fu.req_opcode[1:0] == 2'b01};
        end else if (current_state == LOOP) begin
            if ((~j[1] & j[2] & ~(j[3]^j[0]))
                && opcode == 2'b01 && !repeated)  begin
                j <= j;
                repeated <= 1'b1;
            end else begin
                j <=  j+1;
                repeated <= 1'b0;
            end
        end
    end
end

always @(*) begin
    next_state = IDLE;
    case(current_state)
        IDLE:
        begin
            if (start)
                next_state = NORMALIZE;
        end
        NORMALIZE:
            next_state = LOOP;
        LOOP:
        begin
            if (opcode == 2'b01) begin
                if (j == ITER)
                    next_state = REVERT;
                else
                    next_state = LOOP;
            end else if (opcode == 2'b00) begin
                if (j == ITER - 2)
                    next_state = REVERT;
                else
                    next_state = LOOP;
            end else begin
                if (j == ITER - 1)
                    next_state = REVERT;
                else
                    next_state = LOOP;
            end
        end
        REVERT:
            next_state = POSTSCALE;
        POSTSCALE:
            next_state = IDLE;
    endcase
end

function automatic logic [3:0] leading_bit(input logic [14:0] val);
    logic [7:0] half_word;
    logic [3:0] nibble;
    logic [1:0] pair;
    leading_bit[3] = |val[14:8];
    half_word = leading_bit[3] ? {1'b0, val[14:8]} : val[7:0];
    leading_bit[2] = |half_word[7:4];
    nibble = leading_bit[2] ? half_word[7:4] : half_word[3:0];
    leading_bit[1] = |nibble[3:2];
    pair = leading_bit[1] ? nibble[3:2] : nibble[1:0];
    leading_bit[0] = pair[1];
endfunction

always @(*) begin
    fu.resp_done = 1'b0;
    fu.resp_result = 16'b0;
    // Suppress the increment at the most negative value to saturate.
    negative_x = ~x + {19'b0, x != 20'h80000};
    negative_y = ~y + {19'b0, y != 20'h80000};
    z_subtract = 1'b0;
    shift_next = shift_q;
    shift_right_next = shift_right_q;
    angle_shift = 1'b0;
    neg15x = '0;
    neg19x = '0;
    neg623x = '0;
    postscale_product = '0;
    postscale_result = 16'b0;

    iteration = j;

    xp = x[19] ? negative_x : x;
    ym = y[19] ? negative_y : y;
    k = leading_bit(xp[18:4]);
    div_amt = (k == 4'd14) ? 4'd0 : 4'd13 - k;
    // DIV saturates if the highest numerator bit exceeds the denominator's
    // by at least two positions. A higher denominator bit cancels all
    // lower candidates, avoiding a second priority encoder.
    div_sat = 1'b0;
    for (int i = 0; i < 13; i++)
        div_sat = (div_sat | ym[i+6]) & ~xp[i+5];
    div_sat = div_sat & ~xp[18];

    shift_base = {3'b110, format ~^ k[0]};
    tooBig = (k > shift_base);
    sqrt_amt = tooBig ? k - shift_base : shift_base - k;

    // With 16 iterations DIV spans -13..14, so bit 4 gives the direction.
    delta = iteration - shift_q;
    sh_in = x;
    sh_amt = iteration;
    sh_left = 1'b0;
    if (current_state == NORMALIZE) begin
        if (opcode == 2'b00) begin
            sh_in = x[19] ? negative_y : y;
            sh_amt = {1'b0, div_amt};
            sh_left = 1'b1;
        end else begin
            sh_amt = {1'b0, sqrt_amt};
            sh_left = ~tooBig;
        end
    end else if (current_state == LOOP) begin
        if (opcode == 2'b00) begin
            if (ITER == 16) begin
                sh_left = delta[4];
                sh_amt = delta[4] ? -delta : delta;
            end else begin
                sh_left = iteration <= shift_q;
                sh_amt = sh_left ? shift_q - iteration : iteration - shift_q;
            end
        end
    end else if (current_state == REVERT) begin
        sh_amt = {1'b0, shift_q[4:1]};
        sh_left = shift_right_q;
    end
    for (int i = 0; i < 20; i++)
        sh_pre[i] = sh_left ? sh_in[19-i] : sh_in[i];
    sh_r = $signed({~sh_left & sh_in[19], sh_pre}) >>> sh_amt;
    for (int i = 0; i < 20; i++)
        sh_out[i] = sh_left ? sh_r[19-i] : sh_r[i];

    one_shifted = (16'h4000 >>> iteration);
    if (current_state == LOOP)
        z_subtract = (opcode == 2'b10) ? ~z[15] : y[19];
    z_sum = z + z_subtract + (((current_state == LOOP) ? (opcode[1] ? ((iteration < 5'd5) ? ATAN_LUT[{iteration[2:0], 4'b0} +: 16] : (one_shifted | {15'b0, &iteration[3:0]})) : one_shifted)
                                                       : (current_state == REVERT) ? {16{y[19]}}
                                                       : (z[15] ? 16'hC910 : 16'h36F0)) ^ {16{z_subtract}});

    y_shifted = ((opcode == 2'b01 && y[19]) ? negative_y : y) >>> iteration;
    y_subtract = (opcode == 2'b10) ? z[15] : ~y[19];
    x_subtract = (opcode == 2'b01) ? 1'b1 : (opcode[0] ? y[19] : ~z[15]);

    // LOOP consumes the low 20 bits. In POSTSCALE the same adder
    // computes x - 16x. Only SQRT interprets the 20-bit x as unsigned.
    x_a = {{5{opcode[1] & x[19]}}, x};
    x_b = {x_a[20:16], y_shifted};
    if (current_state == POSTSCALE) begin
        x_b = x_a <<< 4;
        x_subtract = 1'b1;
    end
    x_sum = x_a + (x_b ^ {25{x_subtract}}) + {24'b0, x_subtract};

    // The high bits always carry postscale inputs, avoiding wide muxes.
    // In LOOP the two low sums are independent. POSTSCALE chains them
    // to form -19x = -15x - 4x without adding another clock cycle.
    y_a = {x_sum[24], x_sum[24:20], y};
    y_b = {x_a[23:18], sh_out};
    if (current_state == POSTSCALE) begin
        y_a = {x_sum[24], x_sum};
        y_b = {x_a[24], x_a} << 2;
        y_subtract = 1'b1;
    end
    y_sum = y_a + (y_b ^ {26{y_subtract}}) + {25'b0, y_subtract};

    if (current_state == NORMALIZE) begin
        shift_next = '0;
        shift_right_next = 1'b0;
        case (opcode)
            2'b00: shift_next = {1'b0, div_amt};
            2'b01: begin
                angle_shift = x[19] | ~(|x);
                shift_next = format ? {1'b0, sqrt_amt} : (tooBig ? 5'd7 - sqrt_amt : 5'd7 + sqrt_amt);
                shift_right_next = format & tooBig;
            end
            2'b10: angle_shift = (z > 16'sh6F92 || z < 16'sh906E);
            default: ;
        endcase
    end

    // Each register selects at most one source. A zero mask clears values
    // that will be overwritten before use (e.g. y for COS and SQRT).
    // DIV and COS use z. Only DIV needs z after REVERT.
    z_next = ({16{start && fu.req_opcode[1:0] == OP_COS}} & fu.req_op2)
           | ({16{current_state == NORMALIZE && opcode == OP_COS && !angle_shift}} & z)
           | ({16{(current_state == LOOP && !opcode[0]) || (current_state == REVERT && opcode == OP_DIV) ||
                   (current_state == NORMALIZE && opcode == OP_COS && angle_shift)}} & z_sum);

    y_next = ({20{start && fu.req_opcode[1:0] == OP_DIV}} & {fu.req_op1, 4'b0})
           | ({20{start && fu.req_opcode[1:0] == OP_MAG}} & {fu.req_op2, 4'b0})
           | ({20{current_state == NORMALIZE && opcode == OP_DIV && !div_sat}} & sh_out)
           | ({20{current_state == NORMALIZE && opcode == OP_DIV && div_sat}} & {sh_in[19], {19{~sh_in[19]}}})
           | ({20{current_state == NORMALIZE && opcode == OP_SQRT}} & (sh_out - SQRT_C))
           | ({20{current_state == NORMALIZE && opcode == OP_MAG}} & ($unsigned(ym) >> 2))
           | ({20{current_state == LOOP}} & y_sum[19:0]);

    x_next = ({20{start && fu.req_opcode[1:0] == OP_DIV}} & {fu.req_op2, 4'b0})
           | ({20{start && fu.req_opcode[1:0] != OP_DIV}} & {fu.req_op1, 4'b0})
           | ({20{current_state == NORMALIZE && opcode == OP_DIV}} & xp)
           | ({20{current_state == NORMALIZE && opcode == OP_SQRT}} & (sh_out + SQRT_C))
           | ({20{current_state == NORMALIZE && opcode == OP_MAG}} & ($unsigned(xp) >> 2))
           | ({20{(current_state == NORMALIZE && opcode == OP_COS) ||
                   (current_state == LOOP && opcode == OP_DIV) ||
                   (current_state == REVERT && (opcode == OP_MAG || (opcode == OP_COS && !angle_shift_q)))}} & x)
           | ({20{current_state == LOOP && opcode != OP_DIV}} & x_sum[19:0])
           | ({20{current_state == REVERT && opcode == OP_COS && angle_shift_q}} & negative_x)
           | ({20{current_state == REVERT && opcode == OP_SQRT}} & sh_out);

    if (current_state == POSTSCALE) begin
        if (opcode[0] | opcode[1]) begin
            // -623 = 32*(-19) - 15. COS/MAG use 16*623 - 19 = 9949.
            // SQRT uses 2*(16*623 - 4*19) = 19784, so halve its
            // rounding bias before restoring the factor of two.
            neg15x = {{10{x_sum[24]}}, x_sum};
            neg19x = {{9{y_sum[25]}}, y_sum};
            neg623x = (neg19x <<< 5) + neg15x;
            postscale_product = (opcode[1] ? neg19x : (neg19x <<< 2))
                              - (neg623x <<< 4)
                              + (opcode[1] ? (opcode[0] ? 35'sd32768 : 35'sd131072) : 35'sd65536);
            if (!opcode[1])
                postscale_product = postscale_product <<< 1;
            if (opcode == 2'b11) begin
                // mag: result x 4 (inputs were /4), never negative
                if (|postscale_product[34:31]) begin
                    postscale_result = 16'h7FFF;
                end else begin
                    postscale_result = postscale_product[31:16];
                end
            end else if (~opcode[1] & (postscale_product[34] | postscale_product[33])) begin
                postscale_result = 16'h7FFF;
            end else begin
                postscale_result = postscale_product[33:18];
            end
            if (opcode == 2'b01 && angle_shift_q)
                postscale_result = 16'b0;
            fu.resp_result = postscale_result;
        end else begin
            fu.resp_result = z;
        end

        fu.resp_done = 1'b1;
    end

end

endmodule
