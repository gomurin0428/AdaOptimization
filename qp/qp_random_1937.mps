NAME qp_random_1937
ROWS
 N obj
 L r1
 L r2
COLUMNS
    x1 obj 8
    x2 obj 3
    x2 r2 -5
    x3 obj -9
    x4 obj 6
    x5 r1 -7
    x6 obj 3
    x6 r1 9
    x7 obj -2
    x8 obj 1
RHS
    RHS r1 26
    RHS r2 12
BOUNDS
 LO BND x1 0
 LO BND x2 0
 UP BND x2 4
 LO BND x3 0
 UP BND x3 7
 FR BND x4
 LO BND x5 0
 LO BND x6 0
 UP BND x6 4
 FX BND x7 -3
 FR BND x8
QUADOBJ
    x1 x1 1
    x1 x7 1
    x7 x7 1
ENDATA
