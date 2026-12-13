"""Check the cross-moment bounds and the high-layer energy comparisons."""

from fractions import Fraction as F
from functools import lru_cache
from itertools import product, permutations

if not __debug__:
    raise RuntimeError("run without -O")

a, b, c = F(1, 10), F(2, 5), F(3, 20)
e = F(1, 2) - c
j = F(1, 5)
gamma = F(3, 10)
beta = F(14, 5)
d = e + (e - c) * (j - beta * e / 2)
s0 = d / c
R = 10**12
L0 = 240


def up(n, d):
    assert d > 0
    return -((-n) // d)


# Search the positive tangent grid by comparing derivatives with cleared denominators.
mgrid = 8192


def choose_z(A, B, C):
    m = mgrid
    lo, hi = 0, 64 * m
    s, t = s0.numerator, s0.denominator
    g, w = gamma.numerator, gamma.denominator
    while hi - lo > 1:
        k = (hi + lo) // 2
        den = w * t * m * m * (k + m)
        r = g * k * (t * k + 2 * s * m) * (k + m)
        u = g * k * (t * k * k + 3 * t * m * k + 2 * s * m * m)
        if C * den * den + (u - r) * den * B - u * r * A > 0:
            lo = k
        else:
            hi = k
    return hi


@lru_cache(None)
def coeff(k):
    assert k > 0
    z = F(k, mgrid)
    H = (z + 1) ** 2 / (4 * gamma * z * (z + 2) * (s0 + z) ** 2)
    u = gamma * z * (z * z + 3 * z + 2 * s0) / (z + 1)
    return H.numerator, H.denominator, u.numerator, u.denominator


def tangent(A, B, C, den):
    assert A >= 0 and C >= 0 and A * C >= B * B and den > 0
    if A == 0 or C == 0:
        return 0
    h, h_den, u, v = coeff(choose_z(A, B, C))
    return up(h * (u * u * A + 2 * u * v * B + v * v * C), h_den * v * v * den)


def det(x, y, z):
    return (
        x[0] * (y[1] * z[2] - z[1] * y[2])
        + x[1] * (y[2] * z[0] - z[2] * y[0])
        + x[2] * (y[0] * z[1] - z[0] * y[1])
    )


def determinant(T):
    u, v, w, h = T
    return abs(det(*(tuple(coord - r for coord, r in zip(y, u)) for y in (v, w, h))))


def mesh():
    # Coordinates are integers divided by 240.
    origin = (0, 0, 0)
    A = (0, 0, 6)
    B = (0, 6, 6)
    C = (6, 6, 6)
    P = (3, 3, 6)
    Q = (4, 4, 4)
    templates = []
    for base in [(origin, A, B, P), (origin, Q, B, P), (C, Q, B, P)]:
        for perm in permutations(range(3)):
            for sign in product([-1, 1], repeat=3):
                V = [tuple(sign[i] * v[perm[i]] for i in range(3)) for v in base]
                templates.append((V, determinant(V)))
    for i in range(8):
        for k in range(i, 11):
            for level in range(k, 21 - i - k + 2):
                for V, vol in templates:
                    T = tuple((x + 12 * i, y + 12 * k, z + 12 * level) for x, y, z in V)
                    if all(0 <= x <= y <= z and x + y + z <= L0 for x, y, z in T):
                        yield T, vol


def sym(P, D):
    x, y, z = P
    s = D - x - y - z
    p, q, r = D - x, D - y, D - z
    u, v, w = s + x, s + y, s + z
    assert p * q * r * u * v * w
    n = (q * r * u * (v + w) + p * r * v * (u + w) + p * q * w * (u + v)) * D * D * R
    den = p * q * r * u * v * w
    return up(n, den)


@lru_cache(None)
def vertex(P, D):
    x, y, z = P
    s = D - x - y - z
    marks = (0, x + y, x + z, y + z, x, y, z, x + y + z)

    def cuts(t):
        return tuple(min(s, max(0, t - w)) for w in marks)

    u = cuts(D // 10)
    v = cuts(2 * D // 5)

    def mean(y):
        return 2 * sum(y[:4]) - sum(y)

    def area(u, v):
        # Integral of product of two step functions.
        pos = neg = 0
        for i, x in enumerate(u):
            for j, y in enumerate(v):
                h = x if x < y else y
                if (i < 4) == (j < 4):
                    pos += h
                else:
                    neg += h
        return pos - neg

    def reflected(u, v):
        # Overlap of [0,x] with the reflection [s-y,s].
        return sum(
            (1 if (i < 4) == (j < 4) else -1) * max(0, x + y - s)
            for i, x in enumerate(u)
            for j, y in enumerate(v)
        )

    return (
        s,
        mean(u),
        mean(v),
        area(u, u),
        area(u, v),
        area(v, v),
        reflected(u, u),
        reflected(u, v),
        reflected(v, v),
    )


def summat(U, w):
    # Higher-layer Gram matrices times 2*a*s in scaled coordinates.
    s, x, y, A, B, C, D, E, F = [sum(k * t for k, t in zip(w, row)) for row in zip(*U)]
    even = ((A - D) * s, (B - E) * s, (C - F) * s)
    odd = ((A + D) * s - 2 * x * x, (B + E) * s - 2 * x * y, (C + F) * s - 2 * y * y)
    return even, odd, s


def calc(T, D, enclose=tangent):
    # Verify the affine data at the centre, then evaluate each parity
    # component at the barycentre for the upper interpolant of the density.
    U = [vertex(p, D) for p in T]
    S = tuple(map(sum, zip(*T)))
    assert vertex(S, 4 * D) == tuple(map(sum, zip(*U)))
    E, odd, s = summat(U, (1, 1, 1, 1))
    if E[0] + odd[0] == 0 or E[2] + odd[2] == 0:
        return 0, 0
    W = [sym(p, D) for p in T]
    W0 = sum(W)
    E, odd, s = summat(U, [w + W0 for w in W])
    assert W0 > 0 and s > 0
    den = 40 * s * D

    def cap(Z):
        A, B, C = Z
        assert A >= 0 and C >= 0 and A * C >= B * B
        return enclose(10 * A, 10 * B, 10 * C, den)

    return cap(E) + cap(odd), cap([x + y for x, y in zip(E, odd)])


def marked(enclose=tangent):
    volume = count = val = single = 0
    for T, v in mesh():
        count += 1
        volume += v
        p, q = calc(T, L0, enclose)
        val += v * p
        single += v * q
    assert volume * 6 == L0**3 and count == 31980
    return F(val, 6 * L0**3 * R), F(single, 6 * L0**3 * R)


def triangles(D):
    # Barycentric coordinates (i+sg*t_1,j+sg*t_2,k+sg*t_3)/D.
    for sg in (1, -1):
        lo = (1 - sg) // 2
        total = D - sg
        for x in range(lo, total // 3 + 1):
            for y in range(x, (total - x) // 2 + 1):
                z = total - x - y
                mult = 1 if x == z else 3 if (x == y or y == z) else 6
                yield (x, y, z), sg, mult


def xyzbar(T, sg):
    x, y, z = T
    # 60 D^3 * average of xyz
    return 60 * x * y * z + sg * 20 * (x * y + y * z + z * x) + 5 * (x + y + z) + sg


def first(T, sg, D, n):
    return 3 * n - sum(
        max(0, 3 * (n - x) - sg) - max(0, 3 * (n - D + x) + sg) for x in T
    )


def second(T, sg, D, n):
    def sq(p, h):
        return 6 * p * p - 4 * p * h + 1 if 3 * p > h else 0

    return 6 * n * n - sum(sq(n - x, sg) - sq(n - D + x, -sg) for x in T)


def Vlower(D):
    # Subtract lower enclosures on the first three layers from the full norm.
    assert D % 500 == 0
    V3 = weight = 0
    i = int(c * D)
    k = int(e * D)
    alpha = 1 + j + beta * c / 2
    K = alpha - beta * e
    R0 = K.denominator * beta.denominator * j.denominator
    p = int(R0 * K)
    q = int(R0 * (beta / 2))
    r = int(R0 * j)
    assert (F(p, R0), F(q, R0), F(r, R0)) == (K, beta / 2, j)
    for T, sg, w in triangles(D):
        Xc = first(T, sg, D, i)
        Xe = first(T, sg, D, k)
        Xe2 = second(T, sg, D, k)
        v = 2 * D * (p * Xe - r * Xc) + q * Xe2
        h = xyzbar(T, sg)
        V3 += w * (
            (v * v * 60 * R * c.denominator) // (h * c.numerator * D * (6 * R0) ** 2)
        )
        weight += w
    assert weight == D * D
    V2 = F(0)

    def v2(x):
        z = min(x, e)
        return alpha * z - beta * z * z / 2 - j * min(x, c)

    for m in range(D // 2):
        x = F(m, D)
        y = F(m + 1, D)
        vm = (v2(x) + 4 * v2((x + y) / 2) + v2(y)) / 6
        den = (x + y) / 2 - (x * x + x * y + y * y) / 3
        V2 += vm * vm / (den * c * D)
    norm = (
        c + beta**2 * c**3 / 12 + (d - c) ** 2 / (e - c) + beta**2 * (e - c) ** 3 / 12
    ) / c
    v1 = d * d / c
    v3 = F(V3, 12 * D * D * R)
    return norm - v1 - V2 - v3, v1, V2, v3


def Xu(P, D, n):
    return n - sum(max(0, n - x) - max(0, n - D + x) for x in P)


def xmoment(T, D, sg, enclose=tangent):
    P = [tuple(x + sg * (i == axis) for axis, x in enumerate(T)) for i in range(3)]
    if T[0] + min(sg, 0) == 0:
        y = T[1] + min(sg, 0)
        z = T[2] + min(sg, 0)
        assert z > 0
        return up(R * 10 * D, max(y, 1) * z)
    h = [up(R * D**3, x * y * z) for x, y, z in P]
    X = [Xu(p, D, D // 10) for p in P]
    Y = [Xu(p, D, 2 * D // 5) for p in P]
    assert min(X) >= 0 and min(Y) >= 0

    def upper(A, B):
        x, y = sum(A), sum(B)
        z = sum(r * s for r, s in zip(A, B))
        return 10 * sum(w * ((x + r) * (y + s) + z + r * s) for r, s, w in zip(A, B, h))

    A = upper(X, X)
    B = upper(X, Y)
    C = upper(Y, Y)
    den = 60 * D * D
    return enclose(A, B, C, den)


def lowX(D, enclose=tangent):
    # After restoring the permutation multiplicities, the simplex has
    # area 1/2. The layer normalization is 1/6.
    assert D % 10 == 0
    weight = val = 0
    for T, sg, w in triangles(D):
        val += w * xmoment(T, D, sg, enclose)
        weight += w
    assert weight == D * D
    return F(val, 12 * D * D * R)


def Vupper(D):
    """Bernstein majorization on layer three. Bound V^2/(xyz)."""
    assert D % 20 == 0
    alpha = 1 + j + beta * c / 2
    # V(point) * sqrt(c) is an integer divided by M on the 2D mesh.
    N0 = 2 * D
    M = 100 * N0**2
    p = int(100 * (alpha - beta * e))
    q = int(50 * beta)
    u = int(100 * j)
    assert (F(p, 100), F(q, 100), F(u, 100)) == (alpha - beta * e, beta / 2, j)
    E = int(e * N0)
    C = int(c * N0)

    @lru_cache(None)
    def read(P):
        def sq(n):
            return n * n - sum(max(0, n - x) ** 2 - max(0, n - N0 + x) ** 2 for x in P)

        return N0 * (p * Xu(P, N0, E) - u * Xu(P, N0, C)) + q * sq(E)

    cap = alpha**2 / c
    total = wt = 0
    for T, sg, mul in triangles(D):
        wt += mul
        if T[0] + min(sg, 0) == 0:
            y = max(T[1] + min(sg, 0), 1)
            z = T[2] + min(sg, 0)
            total += mul * up(R * cap.numerator * D, cap.denominator * y * z)
            continue
        P = [tuple(x + sg * (i == axis) for axis, x in enumerate(T)) for i in range(3)]
        h = [up(R * D**3, x * y * z) for x, y, z in P]
        H = sum(h)
        f = [read(tuple(2 * x for x in t)) for t in P]
        num = 0
        for i in range(3):
            for k in range(i, 3):
                if i == k:
                    val = 2 * f[i]
                else:
                    val = (
                        4 * read(tuple(x + y for x, y in zip(P[i], P[k]))) - f[i] - f[k]
                    )
                num += 2 * (H + h[i] + h[k]) * val * val
        total += mul * up(num * c.denominator, 60 * (2 * M) ** 2 * c.numerator)
    assert wt == D**2
    return F(total, 12 * D**2 * R)


def main():
    upper, unsplit = marked()
    B3 = lowX(720)
    M, V1, V2, V3 = Vlower(500)
    # Check the six strict intervals in units of 10^-9.
    for value, floor in zip(
        (B3, upper, unsplit, V2, V3, M),
        (84480478, 43113606, 44939148, 831579237, 252419037, 69252835),
    ):
        assert floor < 10**9 * value < floor + 1
    assert 2 * a < b and b > F(1, 3) and a + b == c + e == F(1, 2)
    assert s0 > 1 and beta * c / 2 > j and 1 + j + beta * c / 2 - beta * e > 0
    assert B3 < F("0.08449") and upper < F("0.04312") and M < F("0.06926")
    assert B3 < F("0.08448049") and upper < F("0.04311362") and M < F("0.06925284")
    gap = c - B3 - upper - gamma * M
    assert F("0.001630") < gap < F("0.001631")
    # Allow 2/10^7 for each enclosure after the inward support shift.
    shift = F(2, 10**7)
    assert B3 + upper + shift < F("0.12762")
    assert M + shift < F("0.06926")
    assert (c - F("0.12762")) / gamma == F("0.07460")
    assert gap - shift * (1 + gamma) > F("0.00162")
    assert gap + shift * (1 + gamma) - F("0.00210") < F("-0.00046")
    assert F("0.0015") / (2 * b * c) > F(1, 90)
    assert F("0.04493") < unsplit < F("0.04495")
    assert c - B3 - unsplit - gamma * M < F("-0.00019")
    # On the semiprime interval [a,b], AB=t. Its integral is >= b-a.
    assert (b - a) * c / d > c
    vals = {
        "B3 upper": B3,
        "high upper": upper,
        "unsplit upper": unsplit,
        "M upper": M,
        "net gap lower": gap,
        "V1": V1,
        "V2 lower": V2,
        "V3 lower": V3,
    }
    # Recover the total norm, then use V3hi to bound the odd energy below.
    V3hi = Vupper(500)
    norm = M + V1 + V2 + V3
    Modd = norm - 2 * (V1 + V3hi)
    assert V3hi < F("0.25283")
    assert Modd - 2 * shift > F("0.07916")
    assert B3 + upper > F("0.12759")
    assert c - B3 - upper - gamma * Modd + shift * (1 + 2 * gamma) < F("-0.00134")
    vals.update(
        {
            "V3 upper": V3hi,
            "odd energy lower": Modd,
            "endpoint cutoff cap": c - B3 - upper - gamma * Modd,
        }
    )
    for key, val in vals.items():
        print("%-22s %.11f" % (key, float(val)))
    print("All rational enclosures verified.")


if __name__ == "__main__":
    main()
