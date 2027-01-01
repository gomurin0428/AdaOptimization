NAME qp_random_0060
ROWS
 N obj
 G r1
COLUMNS
    x1 obj -4
    x1 r1 3
    x2 obj 6
    x3 obj -1
    x4 obj 6
    x4 r1 6
    x5 obj -6
    x5 r1 1
    x6 obj 7
    x6 r1 6
    x7 obj -6
    x7 r1 9
    x8 obj 7
    x8 r1 4
RHS
    RHS r1 -8
BOUNDS
 MI BND x1
 UP BND x1 -1
 MI BND x2
 UP BND x2 2
 LO BND x3 3
 UP BND x3 22
 FR BND x4
 LO BND x5 0
 FR BND x6
 LO BND x7 4
 LO BND x8 0
QUADOBJ
    x2 x2 4
    x2 x4 6
    x2 x5 2
    x2 x7 6
    x2 x8 4
    x4 x4 9
    x4 x5 3
    x4 x7 9
    x4 x8 6
    x5 x5 1
    x5 x7 3
    x5 x8 2
    x6 x6 9
    x7 x7 9
    x7 x8 6
    x8 x8 4
ENDATA
