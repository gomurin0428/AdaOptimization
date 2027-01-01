NAME qp_random_1608
ROWS
 N obj
 G r1
COLUMNS
    x1 obj -1
    x2 obj -1
    x2 r1 5
    x3 obj 1
    x3 r1 -8
    x4 obj 3
    x5 obj 6
    x5 r1 -7
    x6 obj 5
    x6 r1 -5
RHS
    RHS r1 12
BOUNDS
 FR BND x1
 MI BND x2
 UP BND x2 4
 MI BND x3
 UP BND x3 -1
 LO BND x4 0
 UP BND x4 2
 LO BND x5 0
 LO BND x6 0
QUADOBJ
    x2 x2 1
    x2 x3 -3
    x2 x4 -1
    x3 x3 9
    x3 x4 3
    x4 x4 1
ENDATA
