NAME qp_convex_0427
ROWS
 N obj
 L r1
 G r2
COLUMNS
    x1 obj 4
    x1 r1 -2
    x1 r2 7
    x2 obj 7
    x2 r2 7
    x3 obj 7
    x3 r2 7
    x4 obj -3
    x4 r2 9
    x5 obj -1
RHS
    RHS r1 -6
    RHS r2 4
BOUNDS
 FX BND x1 3
 LO BND x2 0
 FX BND x3 0
 LO BND x4 -2
 LO BND x5 0
QUADOBJ
    x3 x3 4
    x3 x4 6
    x3 x5 -2
    x4 x4 9
    x4 x5 -3
    x5 x5 1
ENDATA
