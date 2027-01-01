NAME qp_random_0705
ROWS
 N obj
 E r1
 L r2
COLUMNS
    x1 obj -1
    x2 obj -6
    x3 obj -5
    x3 r2 8
    x4 obj -7
    x5 obj 7
    x5 r1 -3
    x6 obj 4
    x6 r1 7
    x7 obj 6
    x8 obj 3
    x8 r2 -4
    x9 obj 6
    x9 r2 -3
    x10 obj -8
    x10 r1 -2
    x10 r2 -8
    x11 r2 -8
    x12 obj 1
    x12 r2 3
RHS
    RHS r1 4
    RHS r2 -6
BOUNDS
 LO BND x1 0
 UP BND x1 10
 LO BND x2 0
 UP BND x2 19
 FX BND x3 -4
 LO BND x4 -1
 UP BND x4 2
 MI BND x5
 UP BND x5 -3
 MI BND x6
 UP BND x6 -5
 LO BND x7 0
 UP BND x7 3
 FR BND x8
 LO BND x9 0
 UP BND x9 12
 LO BND x10 0
 UP BND x10 16
 LO BND x11 3
 FX BND x12 0
QUADOBJ
    x2 x2 1
    x2 x3 -2
    x2 x4 -1
    x2 x5 -2
    x2 x8 -1
    x3 x3 4
    x3 x4 2
    x3 x5 4
    x3 x8 2
    x4 x4 1
    x4 x5 2
    x4 x8 1
    x5 x5 4
    x5 x8 2
    x8 x8 1
ENDATA
