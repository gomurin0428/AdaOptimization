NAME qp_random_1843
ROWS
 N obj
 L r1
COLUMNS
    x1 obj -5
    x1 r1 -5
    x2 obj -1
    x2 r1 -2
    x3 obj 1
    x4 obj 9
    x4 r1 -5
    x5 obj -7
    x6 obj -7
    x6 r1 4
    x7 obj -6
    x7 r1 -6
RHS
    RHS r1 14
BOUNDS
 LO BND x1 0
 LO BND x2 0
 UP BND x2 7
 LO BND x3 0
 UP BND x3 1
 LO BND x4 -1
 LO BND x5 -5
 LO BND x6 0
 UP BND x6 3
 MI BND x7
 UP BND x7 1
QUADOBJ
    x1 x1 1
    x1 x2 -3
    x1 x3 -2
    x1 x5 -1
    x2 x2 9
    x2 x3 6
    x2 x5 3
    x3 x3 8
    x3 x5 2
    x3 x6 -6
    x5 x5 1
    x6 x6 9
ENDATA
