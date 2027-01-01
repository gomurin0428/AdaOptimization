NAME qp_convex_1760
ROWS
 N obj
 L r1
 L r2
 L r3
 G r4
COLUMNS
    x1 obj -2
    x2 obj -2
    x2 r3 -1
    x3 obj -4
    x3 r4 -7
    x4 obj 4
    x4 r2 -3
    x4 r4 3
    x5 obj 7
    x5 r2 -7
    x6 obj 3
    x6 r2 -4
    x6 r4 -5
    x7 obj 6
    x7 r4 5
RHS
    RHS r2 -54
    RHS r4 -50
BOUNDS
 LO BND x1 -2
 UP BND x1 -1
 LO BND x2 0
 LO BND x3 0
 UP BND x3 4
 LO BND x4 0
 UP BND x4 7
 LO BND x5 3
 LO BND x6 5
 UP BND x6 19
 LO BND x7 0
 UP BND x7 8
QUADOBJ
    x1 x1 4
    x1 x4 6
    x4 x4 9
ENDATA
