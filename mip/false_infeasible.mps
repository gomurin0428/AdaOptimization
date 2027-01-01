NAME false_infeasible
OBJSENSE
    MAX
ROWS
 N obj
 E c1
 G c2
 G c3
COLUMNS
    M0 'MARKER' 'INTORG'
    x1 c1 2
    x2 c1 -9
    x2 c2 -3
    x2 c3 -6
    M2 'MARKER' 'INTEND'
    x3 obj 1
    x3 c2 -3
    x3 c3 2
    x4 c1 -1
    x4 c2 -8
    x4 c3 3
    M4 'MARKER' 'INTORG'
    x5 obj -1
    x5 c1 2
    x5 c3 8
    x6 c1 1
    x6 c2 -5
    MX 'MARKER' 'INTEND'
RHS
    RHS c1 -25
    RHS c2 -23
    RHS c3 -6
BOUNDS
 LO BND x1 0
 UP BND x1 1
 LO BND x2 0
 UP BND x2 3
 LO BND x3 0
 PL BND x3
 LO BND x4 0
 PL BND x4
 LO BND x5 0
 UP BND x5 1
 LO BND x6 0
 UP BND x6 1
ENDATA
