NAME qp_random_0530
ROWS
 N obj
COLUMNS
    x1 obj -5
    x2 obj 1
    x3 obj -6
    x4 obj 3
    x5 obj -3
RHS
BOUNDS
 MI BND x1
 UP BND x1 6
 FR BND x2
 LO BND x3 -3
 UP BND x3 14
 FX BND x4 0
 LO BND x5 0
 UP BND x5 16
QUADOBJ
    x2 x2 9
    x2 x3 3
    x2 x5 -3
    x3 x3 1
    x3 x5 -1
    x5 x5 1
ENDATA
