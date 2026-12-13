"""Check the row and residual bounds for the absolute cross-term mass."""

from fractions import Fraction as F
from functools import lru_cache
from math import factorial, isqrt
from itertools import product, permutations
from verify_cross_moments import triangles, mesh, Xu, xyzbar, up, c, R, L0, s0, gamma

if not __debug__:
    raise RuntimeError("run without -O")
assert (s0, gamma, c) == (F(146, 75), F(3, 10), F(3, 20))
stripe = 8


def improvement(cross, second):
    # Return floor of the improvement over the constant tau=0.
    b = abs(cross)
    if second == 0:
        assert b == 0
        return 0
    assert second > 0
    if b >= stripe * second:
        return stripe * (2 * b - stripe * second)
    return (b * b) // second


def nodes5():
    # Verify the 15-node tetrahedral rule on every monomial of degree at most five.
    den = 420
    rows = []
    for level, num in [(0, 112), (1, -243), (2, 128)]:
        for u in product(range(level + 1), repeat=4):
            if sum(u) == level:
                nn = tuple((2 * m + 1) * 24 // (4 + 2 * level) for m in u)
                assert sum(nn) == 24
                rows.append((nn, num))
    for k in product(range(6), repeat=4):
        if sum(k) > 5:
            continue
        val = 0
        for nom, coef in rows:
            p = coef
            for i, j in zip(nom, k):
                p *= i**j
            val += p
        expected = 6 * den * (24 ** sum(k))
        for i in k:
            expected *= factorial(i)
        assert val * factorial(3 + sum(k)) == expected
    return rows, den


def affine_lower(T, D):
    # Round down the nonnegative affine minorants of W_3/s at the vertices.
    w = [0] * 4
    s = [D - sum(x) for x in T]
    for i, j, _ in permutations(range(3)):
        p = [D - x[i] for x in T]
        q = [D - x[i] - x[j] for x in T]
        a, b, c0 = sum(p), sum(q), sum(s)
        P = a * b * c0
        assert P > 0
        vals = [x * b * c0 + y * a * c0 + z * a * b for x, y, z in zip(p, q, s)]
        Q = max(P, max(vals))
        # alpha_1=4*D*P/(Q*a) and similarly for b and c0.
        for h in range(4):
            w[h] += R * (4 * D) ** 3 * P**2 * 4 * (Q - vals[h]) // Q**4
    return w


def moment(P, T):
    # Original lengths are integers divided by T, with T even.
    # Values of U*sqrt(c), (V-U)*sqrt(c) are computed after multiplying
    # the derivative profiles by 100*T.
    s = T - sum(P)
    assert T % 20 == 0 and s > 0 and s % 2 == 0
    C = 100 * T
    E = 7 * T // 20
    K = 3 * T // 20
    marks = [(0, 1)]
    for x in P:
        marks += [(a + x, -b) for a, b in marks]
    cuts = {0, s // 2}
    terms = []
    for z, sg in marks:
        if z >= E:
            continue
        for p in (E - z, K - z):
            if 0 < p < s:
                cuts.add(min(p, s - p))
        terms.append((z, sg))
    cuts = sorted(cuts)
    sx = sy = 0
    eb = ec = ob = oc = 0
    ea = oa = 0
    for lo, hi in zip(cuts, cuts[1:]):
        u = w = d0 = d1 = e0 = e1 = 0
        for z, sg in terms:
            if lo + z < K:
                u += sg * C
                d0 -= sg * 120 * T
                d1 -= sg * 120 * T
            if lo + z < E:
                d0 += sg * (141 * T - 280 * (lo + z))
                d1 += sg * (141 * T - 280 * (hi + z))
            if s - hi + z < K:
                w += sg * C
                e0 -= sg * 120 * T
                e1 -= sg * 120 * T
            if s - hi + z < E:
                e0 += sg * (141 * T - 280 * (s - lo + z))
                e1 += sg * (141 * T - 280 * (s - hi + z))
        length = hi - lo
        for sign in (1, -1):
            r = u + sign * w
            x = d0 + sign * e0
            y = d1 + sign * e1
            a = length * 6 * r * r
            b = length * 3 * r * (x + y)
            h = length * 2 * (x * x + x * y + y * y)
            if sign == 1:
                sx += length * 2 * r
                sy += length * (x + y)
                oa += a
                ob += b
                oc += h
            else:
                ea += a
                eb += b
                ec += h
    # The common denominator is 12*C^2*T^2*c.
    p = 3 * sx * sx
    q = 3 * sx * sy
    r = 3 * sy * sy
    return (p, q, r, ea * s, eb * s, ec * s, oa * s - p, ob * s - q, oc * s - r)


def highs(grid, D):
    nodes, den = nodes5()
    total = base = vol = count = 0
    T = 24 * D
    normden = den * 24 * 12 * (100 * T) ** 2 * T * T * c.numerator
    evaluate = lru_cache(32768)(lambda p: moment(p, T))
    for tetra, det in grid:
        count += 1
        vol += det
        w = affine_lower(tetra, D)
        if not sum(w):
            continue
        cols = tuple(zip(*tetra))
        val = [0] * 9
        for n, weight in nodes:
            a, b, x, d = n
            point = tuple(a * i + b * j + x * k + d * l0 for i, j, k, l0 in cols)
            factor = (a * w[0] + b * w[1] + x * w[2] + d * w[3]) * weight
            for i, p in enumerate(evaluate(point)):
                val[i] += factor * p
        for a0, b0, d0 in zip(val[::3], val[1::3], val[2::3]):
            assert a0 >= 0 and d0 >= 0 and a0 * d0 >= b0 * b0
            total += det * improvement(b0, d0)
            base += det * a0
    assert vol * 6 == D**3 and count == 31980
    return tuple(
        F(value * c.denominator, 6 * D**3 * R * normden) for value in (total, base)
    )


def lowmass(D):
    # Three- and two-factor layers of R=(|U|-stripe*|V-U|)_+^2
    # and the U^2 mass to be subtracted from the total norm.
    assert D % 20 == 0
    N0 = 2 * D
    C = 3 * N0 // 20
    E = 7 * N0 // 20
    M = 100 * N0**2

    @lru_cache(None)
    def point(P):
        def cuts(n, j):
            return (
                n**j
                - sum(max(0, n - u) ** j for u in P)
                + (sum(max(0, n - N0 + u) ** j for u in P) if len(P) == 3 else 0)
            )

        u = 100 * N0 * cuts(C, 1)
        v = 43 * N0 * cuts(E, 1) + 140 * cuts(E, 2)
        assert u % 5 == 0
        return u, v - 6 * u // 5

    def bound(points):
        n = len(points)
        h = []
        for x in points:
            d = 1
            for u in x:
                d *= u
            assert d > 0
            h.append(up(R * D**n, d))
        w = sum(h)
        ends = [point(tuple(2 * u for u in x)) for x in points]
        A = B = C0 = 0
        for i in range(n):
            for j in range(i, n):
                if i == j:
                    u, v = [2 * q for q in ends[i]]
                else:
                    mid = point(tuple(x + y for x, y in zip(points[i], points[j])))
                    u, v = [4 * z - x - y for z, x, y in zip(mid, ends[i], ends[j])]
                m = 2 * (w + h[i] + h[j])
                A += m * u * u
                B += m * u * v
                C0 += m * v * v
        assert A * C0 >= B * B
        return up(
            (A - improvement(B, C0)) * c.denominator,
            n * (n + 1) * (n + 2) * (2 * M) ** 2 * c.numerator,
        )

    low2 = up2 = 0
    for i in range(D // 2):
        u = min(i, 3 * D // 20) + min(i + 1, 3 * D // 20)
        # E_U = u/(2D), E_(xy)=(3*D*(2i+1)-2*(3i*i+3i+1))/(6D^2).
        d = 3 * D * (2 * i + 1) - 2 * (3 * i * i + 3 * i + 1)
        low2 += 3 * R * u * u * c.denominator // (2 * c.numerator * d)
        if i == 0:
            up2 += up(R * c.denominator, c.numerator * (D - 1))
        else:
            up2 += bound([(i, D - i), (i + 1, D - i - 1)])
    low3 = up3 = count = 0
    for T, sg, w in triangles(D):
        count += w
        points = [tuple(x + sg * (i == j) for j, x in enumerate(T)) for i in range(3)]
        h = sum(Xu(p, D, 3 * D // 20) for p in points)
        low3 += w * (
            R * 60 * D * h * h * c.denominator // (9 * c.numerator * xyzbar(T, sg))
        )
        if T[0] + min(sg, 0) == 0:
            y = max(1, T[1] + min(sg, 0))
            z = T[2] + min(sg, 0)
            up3 += w * up(R * c.denominator * D, c.numerator * y * z)
        else:
            up3 += w * bound(points)
    assert count == D * D
    scale3 = 12 * R * D * D
    profile_floor = c + F(low2, R * D) + F(low3, scale3)
    residual_cap = F(up2, R * D) + F(up3, scale3)
    return profile_floor, residual_cap


def rowfloor(D):
    # On layer three, use a lower affine interpolant of sqrt(Phi).
    # The return value from root is rounded down on the grid 1/(D*R).
    assert D % 20 == 0

    @lru_cache(None)
    def root(P):
        x, y, z, w = [Xu(P, D, i * D // 20) for i in (2, 8, 3, 4)]
        v = 2 * x + z + 2 * w
        if not v:
            return 0
        assert x >= 0 and y >= 0 and v > 0
        rad = (146 * x * x) ** 2 + 18750 * x**3 * y
        h = 6 * (isqrt(rad * R**2) - 146 * x * x * R) // 75
        q = min(h, 10 * v * v * R // 63)
        assert q >= 0
        return isqrt(q * R - up(63 * q * q, 20 * v * v))

    ans = count = 0
    for T, sg, m in triangles(D):
        count += m
        u = sum(
            root(tuple(x + sg * (i == j) for j, x in enumerate(T))) for i in range(3)
        )
        ans += m * ((60 * D * u * u) // (9 * R * xyzbar(T, sg)))
    assert count == D * D
    return F(ans, 12 * D * D * R)


def main():
    row = rowfloor(500)
    low, expense = lowmass(500)
    saving, base = highs(mesh(), L0)
    assert row > F("0.03647")
    assert low > F("0.77190")
    assert expense < F("0.06549")
    assert saving > F("0.21536") and saving <= base
    assert base + low <= 1
    residual = 1 - low + expense - saving
    magnitude = (row - residual / 4) / stripe
    assert magnitude > F("0.00211")
    assert (
        F("0.03647") - (1 - F("0.77190") + F("0.06549") - F("0.21536")) / 4
    ) / stripe > F("0.00211")
    for key, v in (
        ("row lower", row),
        ("low U^2 lower", low),
        ("low residual upper", expense),
        ("high saving lower", saving),
        ("residual upper", residual),
        ("absolute mass lower", magnitude),
    ):
        print("%-24s %.11f" % (key, float(v)))
    print("All absolute-mass inequalities verified.")


if __name__ == "__main__":
    main()
