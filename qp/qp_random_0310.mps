NAME qp_random_0310
ROWS
 N obj
 E r1
 L r2
COLUMNS
    x1 r1 4
    x1 r2 -6
    x2 obj 1
    x2 r1 -9
    x2 r2 6
    x3 obj -6
    x3 r1 -8
    x3 r2 -9
    x4 obj 1
    x4 r1 6
    x4 r2 -9
    x5 obj 5
    x5 r1 -9
    x5 r2 5
    x6 obj -7
    x6 r2 5
    x7 obj 3
    x7 r1 -9
    x7 r2 2
    x8 obj 8
    x8 r1 -4
    x8 r2 6
    x9 obj 5
    x9 r1 -3
    x9 r2 -3
    x10 obj -1
    x10 r1 9
    x10 r2 1
    x11 obj -8
    x11 r1 4
    x11 r2 -3
RHS
    RHS r1 -1
    RHS r2 30
BOUNDS
 LO BND x1 0
 LO BND x2 0
 LO BND x3 0
 LO BND x4 1
 UP BND x4 4
 LO BND x5 0
 UP BND x5 4
 LO BND x6 0
 UP BND x6 4
 LO BND x7 0
 UP BND x7 20
 LO BND x8 0
 UP BND x8 12
 FR BND x9
 LO BND x10 0
 UP BND x10 3
 FR BND x11
QUADOBJ
    x3 x3 9
    x3 x5 -6
    x3 x6 6
    x3 x9 9
    x3 x11 3
    x5 x5 4
    x5 x6 -4
    x5 x9 -6
    x5 x11 -2
    x6 x6 4
    x6 x9 6
    x6 x11 2
    x9 x9 9
    x9 x11 3
    x11 x11 1
ENDATA
