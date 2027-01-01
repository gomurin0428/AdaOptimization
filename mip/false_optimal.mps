NAME false_optimal
ROWS
 N obj
 L c1
 L c2
COLUMNS
    x1 obj 1
    x1 c1 2
    x1 c2 -1
    M1 'MARKER' 'INTORG'
    x2 obj 0
    M2 'MARKER' 'INTEND'
    x3 obj -2
    x3 c1 -3
    x3 c2 1
RHS
    RHS c1 1
RANGES
    RNG c1 1
BOUNDS
 FR BND x1
 FX BND x2 0
 LO BND x3 1
 PL BND x3
ENDATA
