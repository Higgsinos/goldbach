"""Check the seven-moment symmetric witness and the seven-factor responses."""

from fractions import Fraction as F
from itertools import product, permutations
from math import factorial
from functools import lru_cache
from collections import defaultdict

if not __debug__:
    raise RuntimeError("run without -O")


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def det(M):
    if len(M) == 1:
        return M[0][0]
    return sum(
        x * (-1) ** i * det([q[:i] + q[i + 1 :] for q in M[1:]])
        for i, x in enumerate(M[0])
        if x
    )


def triangles(M):
    # 2D centred grid. Offsets are measured in half-steps.
    d = 2
    origin = (0, 0)
    A = (0, 1)
    B = (1, 1)
    templates = []
    for p in permutations(range(d)):
        for sg in product([-1, 1], repeat=d):
            T = [tuple(sg[i] * v[p[i]] for i in range(d)) for v in (origin, A, B)]
            templates.append(T)
    for i in range(M // 2 + 1):
        for j in range(i, M - i + 2):
            for T in templates:
                U = tuple((2 * i + x, 2 * j + y) for x, y in T)
                if all(0 <= x <= y and x + y <= 2 * M for x, y in U):
                    yield U, 1


def tetra(M):
    origin = (0, 0, 0)
    A = (0, 0, 6)
    B = (0, 6, 6)
    C = (6, 6, 6)
    P = (3, 3, 6)
    Q = (4, 4, 4)
    templates = []
    for base in [(origin, A, B, P), (origin, Q, B, P), (C, Q, B, P)]:
        v = abs(det([[y - x for y, x in zip(row, base[0])] for row in base[1:]]))
        for p in permutations(range(3)):
            for sg in product([-1, 1], repeat=3):
                T = [tuple(sg[i] * a[p[i]] for i in range(3)) for a in base]
                templates.append((T, v))
    for i in range(M // 3 + 2):
        for j in range(i, (M - i) // 2 + 3):
            for k in range(j, M - i - j + 3):
                for T, v in templates:
                    U = tuple((12 * i + x, 12 * j + y, 12 * k + z) for x, y, z in T)
                    if all(0 <= x <= y <= z and x + y + z <= 12 * M for x, y, z in U):
                        yield U, v


def vertex(P, D):
    # Scaled cuts, integrals of step functions, and their reflected products.
    s = D - sum(P)
    terms = [(0, 1)]
    for x in P:
        terms += [(r + x, -h) for r, h in terms]

    def steps(t):
        return [(min(s, max(0, t - r)), w) for r, w in terms]

    def area(a, b):
        return sum(x * y * min(z, w) for z, x in a for w, y in b)

    def rev(a, b):
        return sum(x * y * max(0, z + w - s) for z, x in a for w, y in b)

    a, b, c = [steps(t) for t in (D // 10, 2 * D // 5, 3 * D // 20)]
    cuts = [(a, b), (a, a), (c, c), (a, c)]
    m = [sum(x * y for x, y in w) for w in (a, b, c)]
    if len(P) == 2:
        return [s] + m
    return [s] + m + [area(*p) for p in cuts] + [rev(*p) for p in cuts]


def wlow(P, D):
    # Round down each term of 2^25 times the density at the coordinatewise minimum.
    s = D - sum(P)
    R = 2**25 * D
    if len(P) == 2:
        return sum(R // (D - x) for x in P)
    return sum(
        R * D // ((D - x) * (s + z))
        for i, x in enumerate(P)
        for j, z in enumerate(P)
        if i != j
    )


def cubic(x, y, z):
    X, Y, Z = sum(x), sum(y), sum(z)
    return (
        (X * Y + dot(x, y)) * Z
        + dot(x, z) * Y
        + dot(y, z) * X
        + 2 * sum(a * b * c for a, b, c in zip(x, y, z))
    )


def triples(d, M):
    # For three marks: one residual, even residual, odd residual of size >=3.
    D = (2 if d == 2 else 12) * M
    assert D % 20 == 0
    vol = count = 0
    grid = triangles(M) if d == 2 else tetra(M)
    V = lru_cache(None)(lambda x: vertex(x, D))
    for T, mult in grid:
        count += 1
        vol += mult
        W = wlow(tuple(map(min, zip(*T))), D)
        s, a, b, c, *q = zip(*(V(x) for x in T))
        u = min(s) + max(s)
        assert u > 0 and W > 0
        e = [u - v for v in s]
        weight = (W * 2**30 // (u * u)) * mult
        Q = [2 * cubic(x, y, e) for x, y in [(a, b), (a, a), (c, c), (a, c)]]
        yield Q, weight
        if d == 3:
            Y = [cubic(x, s, e) for x in q]
            yield [x - y for x, y in zip(Y[:4], Y[4:])], weight
            yield [x + y - z for x, y, z in zip(Y[:4], Y[4:], Q)], weight
    assert count == {2: 80000, 3: 255960}[d]
    assert vol * factorial(d) == D**d


def denominator(d, M):
    n = d + 1
    D = (2 if d == 2 else 12) * M
    return factorial(d) * D ** (d + 1) * n * (n + 1) * (n + 2) * 2**55


def part(d, M, grouper):
    # Unscaled four columns are AB, A^2, C^2, AC with C=X_c/sqrt(a).
    buckets = defaultdict(lambda: [0] * 4)
    for q, w in triples(d, M):
        f, a, c, b = q
        assert a >= 0 and c >= 0 and b * b <= a * c
        if not a + c:
            continue
        i = grouper(f, a, c, b)
        if i is None:
            continue
        y = buckets[i]
        for j in range(4):
            y[j] += q[j] * w
    den = denominator(d, M)
    return {i: [F(20 * a, den) for a in q] for i, q in buckets.items()}


def table(grouper, M=200, N=40):
    T = part(2, M, grouper)
    for k, v in part(3, N, grouper).items():
        if k in T:
            T[k] = [x + y for x, y in zip(T[k], v)]
        else:
            T[k] = v
    return T


def smallkey(f, a, c, b):
    w = abs(f) + a + c + abs(b)
    return tuple((10 * x + w) // (2 * w) for x in (f, a, c, b))


def solve(M, y):
    # Gaussian elimination over the exact rational field.
    A = [r[:] + [t] for r, t in zip(M, y)]
    n = len(y)
    for i in range(n):
        k = next(k for k in range(i, n) if A[k][i])
        A[i], A[k] = A[k], A[i]
        t = A[i][i]
        A[i] = [r / t for r in A[i]]
        for j in range(n):
            if j != i:
                A[j] = [u - A[j][i] * v for u, v in zip(A[j], A[i])]
    x = [t[-1] for t in A]
    assert [dot(r, x) for r in M] == y
    return x


def check(T):
    assert len(T) == 154
    assert all(row[1] + row[2] > 0 for row in T.values())
    rows = [T[i] for i in sorted(T)]
    cap = F(99, 100)
    t = F(153, 1000)
    targets = [t, t, 3 * t / 2, t, t - F(1, 10), 3 * (t - F(3, 20)) / 2, t - F(3, 20)]
    sh = {
        110,
        111,
        112,
        113,
        114,
        120,
        122,
        124,
        128,
        136,
        139,
        141,
        142,
        143,
        144,
        145,
        146,
    }
    sk = {6, 21, 105}
    split = [91, 93, 101]
    freeh = split + [123, 125, 153]
    freek = [89]

    def calc(x):
        h = [cap if i in sh else F(0) for i in range(154)]
        k = [cap if i in sk else F(0) for i in range(154)]
        for i, v in zip(freeh, x):
            h[i] = v
            if i in split:
                k[i] = cap - v
        k[freek[0]] = x[6]
        values = [dot(v, h) for v in zip(*rows)] + [
            dot(v, k) for v in list(zip(*rows))[1:]
        ]
        return values, h, k

    b = calc([F(0)] * 7)[0]
    cols = [calc([F(i == j) for j in range(7)])[0] for i in range(7)]
    M = [[v - u for v in z] for u, z in zip(b, zip(*cols))]
    x = solve(M, [a - v for a, v in zip(targets, b)])
    assert all(F(1, 10) < v < F(9, 10) for v in x)
    # The first inverse column varies the AB moment while fixing the other six.
    direction = solve(M, [F(i == 0) for i in range(7)])
    assert max(map(abs, direction)) < 3000
    for step in (F(-1, 10**7), F(1, 10**7)):
        new_x = [v + step * w for v, w in zip(x, direction)]
        assert all(0 < v < cap for v in new_x)
        updated = calc(new_x)[0]
        assert updated[0] == targets[0] + step and updated[1:] == targets[1:]
        assert F(10, 10**16) < step**2
    print("First inverse column bounded by 3000. Inward shift verified.")
    values, h, k = calc(x)
    assert values == targets
    assert all(a >= 0 and b >= 0 and a + b <= cap for a, b in zip(h, k))
    print("coefficients", *[round(float(v), 10) for v in x])
    print("moments", values)
    print("Symmetric witness verified exactly.")


def check_seven():
    # Check the common short zeros and the independence of the two long responses.
    readings = []
    for i in (34, 55):
        coords = (6, 6, 6, 11, 21, i, 150 - i)
        assert sum(coords) == 200
        subs = [
            (dot(mask, coords), (-1) ** sum(mask), mask)
            for mask in product((0, 1), repeat=7)
        ]

        def power(r, k=1):
            return F(sum(sig * max(r - s, 0) ** k for s, sig, _ in subs), 200**k)

        for r, idx in ((20, 3), (30, 4)):
            assert power(r) == 0 and all(s != r for s, _, _ in subs)
            assert sum(sig for s, sig, _ in subs if s < r) == 2
            grad = [-sum(sig * u[j] for s, sig, u in subs if s < r) for j in range(7)]
            assert grad == [-1] * 3 + [-2 * (j == idx) for j in range(3, 7)]
        val = F(43, 100) * power(70) + F(7, 5) * power(70, 2) - F(1, 5) * power(30)
        readings.append((power(80), val))
    assert readings == [(F(4, 200), -F(3059, 200000)), (0, F(3059, 200000))]
    assert det([list(t) for t in readings]) != 0
    assert F(153, 1000) / (F(99, 100) * F(3, 20)) == F(34, 33)
    print("Seven-factor test and row cost 34/33 verified.")


if __name__ == "__main__":
    check_seven()
    check(table(smallkey))
