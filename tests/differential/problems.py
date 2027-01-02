"""Random problems for the differential tests, each from a random generator of
its own (random.Random), so that a failure can be repeated by its number."""

INFINITY = 1e20


def _density(r):
    return r.choice([0.3, 0.6, 1.0])


def _entry(r, density, size=9):
    return r.randint(-size, size) if r.random() < density else 0


def _bounds(r):
    kind = r.randrange(8)
    if kind == 0:
        return -INFINITY, INFINITY
    if kind == 1:
        return -INFINITY, r.randint(-9, 9)
    low = r.choice([0, 0, 0, r.randint(-9, 5)])
    if kind == 2:
        return low, low
    if kind in (3, 4, 5):
        return low, low + r.randint(0, 20)
    return low, INFINITY


def _row_bounds(r, value):
    """Bounds of a row around value, so that a point with it stays feasible"""
    kind = r.randrange(5)
    slack = r.choice([0, 0, r.randint(0, 9)])
    if kind == 0:
        return value, value
    if kind == 1:
        return value - slack, INFINITY
    if kind == 2:
        return value - slack, value + r.randint(0, 9)
    return -INFINITY, value + slack


def random_lp(r):
    """Anything: often infeasible or unbounded"""
    n, m = r.randint(1, 12), r.randint(0, 12)
    density = _density(r)
    a = [[_entry(r, density) for _ in range(n)] for _ in range(m)]
    bounds = [_bounds(r) for _ in range(n)]
    rows = [_row_bounds(r, r.randint(-10, 30)) for _ in range(m)]
    return {"sense": r.randrange(2),
            "cost": [r.randint(-9, 9) for _ in range(n)], "a": a,
            "lower": [b[0] for b in bounds], "upper": [b[1] for b in bounds],
            "row_min": [b[0] for b in rows], "row_max": [b[1] for b in rows]}


def feasible_lp(r, largest=30, scale=False):
    """Feasible by construction, and bounded for most of the costs. Small
    integers make many of them degenerate."""
    n, m = r.randint(2, largest), r.randint(1, largest)
    density = _density(r)
    a = [[_entry(r, density) for _ in range(n)] for _ in range(m)]
    lower, upper, x = [], [], []
    for _ in range(n):
        low = r.choice([0, 0, r.randint(-5, 5)])
        x.append(low + r.choice([0, 0, r.randint(0, 6)]))
        lower.append(low)
        upper.append(r.choice([INFINITY, x[-1] + r.randint(0, 9)]))
    rows = [_row_bounds(r, sum(c * v for c, v in zip(row, x))) for row in a]
    #  The gradient is a sum of rows and bounds that hold at x.
    cost = [0] * n
    for row, (low, high) in zip(a, rows):
        y = (r.randint(0, 3) if low > -INFINITY else 0) - (
            r.randint(0, 3) if high < INFINITY else 0)
        cost = [c + y * v for c, v in zip(cost, row)]
    for j in range(n):
        if r.random() < 0.7:
            cost[j] += r.randint(0, 5)
    p = {"sense": 0, "cost": cost, "a": a, "lower": lower, "upper": upper,
         "row_min": [b[0] for b in rows], "row_max": [b[1] for b in rows]}
    if r.random() < 0.5:
        p["sense"], p["cost"] = 1, [-c for c in cost]
    if scale:
        _scale(r, p)
    return p


def _scale(r, p):
    """The same problem in badly chosen units"""
    n, m = len(p["cost"]), len(p["a"])
    col = [10.0 ** r.uniform(-3, 3) for _ in range(n)]
    row = [10.0 ** r.uniform(-3, 3) for _ in range(m)]

    def times(value, factor):
        return value if abs(value) >= INFINITY else value * factor

    p["a"] = [[v * row[i] * col[j] for j, v in enumerate(line)]
              for i, line in enumerate(p["a"])]
    p["cost"] = [c * col[j] for j, c in enumerate(p["cost"])]
    p["lower"] = [times(v, 1 / col[j]) for j, v in enumerate(p["lower"])]
    p["upper"] = [times(v, 1 / col[j]) for j, v in enumerate(p["upper"])]
    p["row_min"] = [times(v, row[i]) for i, v in enumerate(p["row_min"])]
    p["row_max"] = [times(v, row[i]) for i, v in enumerate(p["row_max"])]


def degenerate_lp(r):
    """A transportation problem with equal costs and supplies, or an
    assignment: most vertices are degenerate, most optima are not unique."""
    rows, cols = r.randint(2, 6), r.randint(2, 6)
    units = r.randint(1, 3)
    supply = [units * cols] * rows
    demand = [units * rows] * cols
    n = rows * cols
    a = ([[1 if j // cols == i else 0 for j in range(n)]
          for i in range(rows)]
         + [[1 if j % cols == i else 0 for j in range(n)]
            for i in range(cols)])
    sizes = supply + demand
    equations = r.random() < 0.5
    return {"sense": 0, "cost": [r.randint(1, 3) for _ in range(n)], "a": a,
            "lower": [0] * n, "upper": [INFINITY] * n,
            "row_min": [s if equations or i >= rows else -INFINITY
                        for i, s in enumerate(sizes)],
            "row_max": [s if equations or i < rows else INFINITY
                        for i, s in enumerate(sizes)]}


def dense_lp(r):
    """Numbers without structure, of a size where rounding errors add up"""
    n, m = r.randint(20, 60), r.randint(20, 60)
    a = [[r.gauss(0, 1) for _ in range(n)] for _ in range(m)]
    x = [max(0.0, r.gauss(0, 1)) for _ in range(n)]
    y = [max(0.0, r.gauss(0, 1)) for _ in range(m)]
    limits = [sum(c * v for c, v in zip(row, x))
              + (0.0 if y[i] > 0 else r.random()) for i, row in enumerate(a)]
    cost = [-sum(a[i][j] * y[i] for i in range(m))
            + (0.0 if x[j] > 0 else r.random()) for j in range(n)]
    return {"sense": 0, "cost": cost, "a": a,
            "lower": [0] * n, "upper": [INFINITY] * n,
            "row_min": [-INFINITY] * m, "row_max": limits}


def infeasible_lp(r):
    """One row contradicts a sum of others."""
    p = feasible_lp(r, 15)
    n = len(p["cost"])
    row, low = [0] * n, 0
    for line, bound in zip(p["a"], p["row_min"]):
        y = r.randint(0, 2) if bound > -INFINITY else 0
        row = [c + y * v for c, v in zip(row, line)]
        low += y * bound
    p["a"].append(row)
    p["row_min"].append(-INFINITY)
    p["row_max"].append(low - r.randint(1, 3))
    return p


def unbounded_lp(r):
    """A ray that every row and bound allows, and that improves the cost"""
    p = feasible_lp(r, 12)
    n = len(p["cost"])
    ray = [r.randint(0, 2) for _ in range(n)]
    ray[r.randrange(n)] = 1
    p["upper"] = [INFINITY if ray[j] else u
                  for j, u in enumerate(p["upper"])]
    for i, row in enumerate(p["a"]):
        change = sum(c * v for c, v in zip(row, ray))
        if change > 0:
            p["row_max"][i] = INFINITY
        elif change < 0:
            p["row_min"][i] = -INFINITY
    gain = sum(c * v for c, v in zip(p["cost"], ray))
    j = ray.index(max(ray))
    sign = 1 if p["sense"] == 1 else -1
    p["cost"][j] += sign * (abs(gain) + 1)
    return p


LINEAR = {
    "random": random_lp,
    "feasible": feasible_lp,
    "scaled": lambda r: feasible_lp(r, 15, scale=True),
    "degenerate": degenerate_lp,
    "dense": dense_lp,
    "infeasible": infeasible_lp,
    "unbounded": unbounded_lp,
}


def assignment(r):
    """Costs from a small range make most optima ties."""
    cols = r.randint(1, 24)
    rows = r.randint(1, cols)
    size = r.choice([1, 3, 1000, 10**12])
    return [[r.randint(-size, size) for _ in range(cols)]
            for _ in range(rows)]


def network(r):
    """Often without a flow; small costs make many optima ties. Costs can be
    negative, also around a cycle."""
    nodes = r.randint(2, 14)
    supply = [0] * nodes
    for _ in range(r.randint(1, nodes)):
        a, b, amount = r.randrange(nodes), r.randrange(nodes), r.randint(0, 9)
        supply[a] += amount
        supply[b] -= amount
    if r.random() < 0.05:
        supply[r.randrange(nodes)] += 1
    size = r.choice([1, 9, 1000])
    low = r.choice([0, 0, -size])
    arcs = [(r.randrange(nodes), r.randrange(nodes), r.randint(0, 12),
             r.randint(low, size))
            for _ in range(r.randint(1, 5 * nodes))]
    return {"supply": supply, "arcs": arcs}


def network_lp(net):
    """The same as a linear program: flows between zero and the capacities"""
    nodes, arcs = len(net["supply"]), net["arcs"]
    a = [[(arc[0] == i) - (arc[1] == i) for arc in arcs]
         for i in range(nodes)]
    return {"sense": 0, "cost": [arc[3] for arc in arcs], "a": a,
            "lower": [0] * len(arcs), "upper": [arc[2] for arc in arcs],
            "row_min": list(net["supply"]), "row_max": list(net["supply"])}


def transportation(r):
    """Costs, supplies and demands; about a third have too few goods."""
    sources, destinations = r.randint(1, 8), r.randint(1, 8)
    size = r.choice([1, 9, 1000])
    cost = [[r.randint(-size // 9, size) for _ in range(destinations)]
            for _ in range(sources)]
    supply = [r.randint(0, 20) for _ in range(sources)]
    demand = [0] * destinations
    for i, amount in enumerate(supply):
        for _ in range(amount):
            if r.random() < 0.8:
                demand[r.randrange(destinations)] += 1
    if r.random() < 0.3:
        demand[r.randrange(destinations)] += r.randint(0, 9)
    return cost, supply, demand


def transportation_lp(problem):
    cost, supply, demand = problem
    rows, cols = len(supply), len(demand)
    n = rows * cols
    return {"sense": 0, "cost": [v for row in cost for v in row],
            "a": [[1 if j // cols == i else 0 for j in range(n)]
                  for i in range(rows)]
            + [[1 if j % cols == i else 0 for j in range(n)]
               for i in range(cols)],
            "lower": [0] * n, "upper": [INFINITY] * n,
            "row_min": [-INFINITY] * rows + list(demand),
            "row_max": list(supply) + list(demand)}


def _integer_boxes(r, p, share):
    """Marks variables as integers and gives those finite bounds"""
    n = len(p["cost"])
    p["integer"] = [r.random() < share for _ in range(n)]
    for j in range(n):
        if p["integer"][j]:
            if p["lower"][j] <= -INFINITY:
                p["lower"][j] = min(p["upper"][j], 0) - r.randint(0, 9)
            if p["upper"][j] >= INFINITY:
                p["upper"][j] = p["lower"][j] + r.randint(0, 9)
    return p


def random_mip(r):
    """Small, often infeasible or unbounded"""
    p = random_lp(r)
    return _integer_boxes(r, p, r.choice([0.5, 1.0]))


def feasible_mip(r):
    p = feasible_lp(r, 9)
    cost = p["cost"]
    p["cost"] = [c + r.randint(-3, 3) for c in cost]
    return _integer_boxes(r, p, r.choice([0.5, 1.0, 1.0]))


def knapsack_mip(r):
    """Several knapsacks for the same items, which are taken or not"""
    n, m = r.randint(5, 16), r.randint(1, 3)
    weight = [[r.randint(5, 60) for _ in range(n)] for _ in range(m)]
    return {"sense": 1, "cost": [r.randint(5, 60) for _ in range(n)],
            "a": weight, "lower": [0] * n, "upper": [1] * n,
            "row_min": [-INFINITY] * m,
            "row_max": [sum(row) // r.randint(2, 4) for row in weight],
            "integer": [True] * n}


MIXED = {
    "mip random": random_mip,
    "mip feasible": feasible_mip,
    "mip knapsack": knapsack_mip,
}


def _gram(r, n, rank):
    """A positive semidefinite matrix of small integers"""
    factor = [[r.randint(-3, 3) if r.random() < 0.6 else 0 for _ in range(n)]
              for _ in range(rank)]
    return [[sum(row[i] * row[j] for row in factor) for j in range(n)]
            for i in range(n)]


def convex_qp(r):
    """A quadratic term of any rank over a feasible linear program"""
    p = feasible_lp(r, 15)
    n = len(p["cost"])
    if p["sense"] == 1:
        p["sense"], p["cost"] = 0, [-c for c in p["cost"]]
    p["q"] = _gram(r, n, r.choice([1, n // 2 + 1, n]))
    p["cost"] = [c + r.randint(-5, 5) for c in p["cost"]]
    return p


def random_qp(r):
    """Often infeasible, or unbounded where the quadratic term is flat"""
    p = random_lp(r)
    p["sense"] = 0
    p["q"] = _gram(r, len(p["cost"]), r.randint(0, len(p["cost"])))
    return p


def least_squares_qp(r):
    """Real numbers: the point of a box and some half-spaces that is nearest
    to another one in a random norm"""
    n, m = r.randint(2, 30), r.randint(0, 10)
    factor = [[r.gauss(0, 1) for _ in range(n)] for _ in range(n + 2)]
    q = [[sum(row[i] * row[j] for row in factor) for j in range(n)]
         for i in range(n)]
    target = [r.gauss(0, 2) for _ in range(n)]
    a = [[r.gauss(0, 1) for _ in range(n)] for _ in range(m)]
    return {"sense": 0, "q": q, "a": a,
            "cost": [-sum(q[i][j] * target[j] for j in range(n))
                     for i in range(n)],
            "lower": [-1.0] * n, "upper": [1.0] * n,
            "row_min": [-INFINITY] * m,
            "row_max": [r.random() for _ in range(m)]}


def control_qp(r):
    """The inputs that bring a linear system back to zero in a number of
    steps, and its states on the way. These fall far below the rounding errors
    of the first ones, and have to be right by themselves."""
    states, inputs, steps = r.randint(1, 4), r.randint(1, 2), r.randint(5, 20)
    size = states + inputs
    n, m = size * steps, states * steps
    a = [[0] * n for _ in range(m)]
    effects = [[r.uniform(-1, 1) for _ in range(inputs)]
               for _ in range(states)]
    for i in range(states):
        #  What the next state has of the last ones: 0.9 of them at most
        shares = [r.uniform(-1, 1) for _ in range(states)]
        total = max(0.1, sum(map(abs, shares)))
        shares = [0.6 * share / total + (0.3 if i == j else 0)
                  for j, share in enumerate(shares)]
        for step in range(steps):
            row, first = a[step * states + i], step * size
            row[first + i] = 1
            for j, effect in enumerate(effects[i], first + states):
                row[j] = -effect
            if step > 0:
                row[first - size:first - inputs] = [-s for s in shares]
    price = 10.0 ** r.randint(-3, 1)
    limit = r.choice([INFINITY, INFINITY, 1.0, 0.3])
    start = [r.uniform(-1, 1) for _ in range(states)] + [0] * (m - states)
    q = [[0] * n for _ in range(n)]
    for j in range(n):
        q[j][j] = 1 if j % size < states else price
    highest = ([INFINITY] * states + [limit] * inputs) * steps
    return {"sense": 0, "q": q, "a": a, "cost": [0] * n,
            "lower": [-high for high in highest], "upper": highest,
            "row_min": start, "row_max": start}


QUADRATIC = {
    "qp convex": convex_qp,
    "qp random": random_qp,
    "qp least squares": least_squares_qp,
    "qp control": control_qp,
}
