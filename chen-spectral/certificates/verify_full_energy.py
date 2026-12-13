"""Check the total-energy comparison and the local eight-factor polynomial identities."""

from itertools import product
from math import isqrt
from fractions import Fraction as F
from functools import lru_cache
from verify_cross_moments import triangles, Xu, xyzbar, c, vertex, mesh, R
from verify_absolute_mass import affine_lower
from verify_symmetric_witness import cubic

if not __debug__:
    raise RuntimeError("run without -O")


def sqrt_down(num, den):
    assert num >= 0 and den > 0
    return isqrt((num * R**2) // den)


def invh(t, w):
    # For r=t/w, a lower bound to R*h(r)/r.
    # h(r)/r=150/(146+sqrt(146^2+18750*r)).
    return (150 * R * R) // (146 * R + sqrt_down(146**2 * w + 18750 * t, w) + 1)


def low(D):
    @lru_cache(None)
    def lower(P):
        x = Xu(P, D, D // 10)
        y = Xu(P, D, 2 * D // 5)
        assert x >= 0 and y >= 0
        if x == 0 or y == 0:
            return 0, 0
        r = invh(y, x)
        # R*D*sqrt(G), R*D*A*h
        return isqrt(10 * x * y * r * R), isqrt(10 * y * y * r * r)

    m = n = 0
    for T, sg, k in triangles(D):
        pts = [tuple(z + sg * (i == j) for j, z in enumerate(T)) for i in range(3)]
        g, h = map(sum, zip(*(lower(p) for p in pts)))
        m += k * ((60 * D * g * g) // (9 * R * xyzbar(T, sg)))
        n += k * ((60 * D * h * h) // (9 * R * xyzbar(T, sg)))
    return F(m, 12 * D * D * R), F(n, 12 * D * D * R)


def high(grid, D):
    total_m = total_n = total_f = count = 0
    for T, det in grid:
        count += 1
        W = affine_lower(T, D)
        s, x, y, aa, ab, bb, ra, rc, rb = zip(*(vertex(v, D) for v in T))
        M = [cubic(t, s, W) for t in [aa, ab, bb]]
        K = [cubic(t, s, W) for t in [ra, rc, rb]]
        Z = [cubic(l0, l1, W) for l0, l1 in [(x, x), (x, y), (y, y)]]
        for sg in [-1, 1]:
            a, b, e = [l0 + sg * l1 - (1 + sg) * l2 for l0, l1, l2 in zip(M, K, Z)]
            assert a >= 0 and e >= 0 and a * e >= b * b
            if b <= 0:
                continue
            total_m += det * (b * invh(e, b) // R)
            total_n += det * ((b * b * invh(b, a) ** 2) // (a * R**2))
            total_f += det * b
    assert count == 31980 and D == 240
    den = 6 * D**5 * 120 * R
    return tuple(F(5 * x, den) for x in (total_m, total_n, total_f))


def open_image():
    # Use lengths in units of 1/300 and compensate shifts of entries 4–7 in entry 8.
    coords = (6, 9, 9, 18, 32, 43, 75, 108)
    assert sum(coords) == 300
    subseqs = []
    for bits in product([0, 1], repeat=8):
        size = sum(x * y for x, y in zip(bits, coords))
        h = [bits[i] - bits[-1] for i in range(3, 7)]
        subseqs.append((size, (-1) ** sum(bits), h))
    rows = []
    for cutoff, num in ((30, 2), (45, 1), (120, 1), (105, 0)):
        assert min(abs(x - cutoff) for x, _, _ in subseqs) == 2
        use = [(x, t, h) for x, t, h in subseqs if x < cutoff]
        assert num == sum(t for x, t, h in use)
        assert not sum(t * (cutoff - x) for x, t, h in use)
        rows.append([-sum(t * h[i] for x, t, h in use) for i in range(4)])
        if cutoff != 105:
            continue
        assert not sum(t * (cutoff - x) ** 2 for x, t, h in use)
        assert all(
            sum(t * (cutoff - x) * h[i] for x, t, h in use) == 0 for i in range(4)
        )
        Q = [
            [sum(t * h[i] * h[j] for x, t, h in use) for j in range(4)]
            for i in range(4)
        ]
        assert Q == [[0, 2, 2, -2], [2, 2, 2, 0], [2, 2, 2, 0], [-2, 0, 0, -2]]
    assert rows == [[-2, 0, 0, 0], [0, -2, 1, 0], [2, 4, 1, 3], [0, -2, -2, 2]]
    from verify_symmetric_witness import det

    assert abs(det(rows)) == 60
    assert [sum(x * y for x, y in zip(row, [0, 1, 2, 3])) for row in rows] == [
        0,
        0,
        15,
        0,
    ]
    print("Eight-factor open image and polynomial coefficients checked.")


def main():
    open_image()
    m0, n0 = low(500)
    m1, n1, _ = high(mesh(), 240)
    m = m0 + m1
    n = n0 + n1
    assert m - F(2, 10**7) > F(".0700")
    assert n - F(6, 10**7) > F(".0352")
    assert F(".12762") - F(".0352") * 5 / 6 < F(".0984")
    # h(1) is bracketed by the monotone defining equation.
    eps = F(1, 10**16)
    eps_s = F(141, 100) * eps / c
    s0 = F(146, 75)
    assert F(".4333") * s0 + F(".4333") ** 2 * 5 / 6 < 1
    assert F(".43334") * (s0 - eps_s) + F(".43334") ** 2 * 5 / 6 > 1
    assert F(".06499") < c * F(".4333") < c * F(".43334") < F(".06501")
    assert c * F(".43334") ** 2 < F(".02817")
    assert F(".0984") - F(".06499") < F(".0335")
    assert F(".0352") - F(".02817") > F(".007")
    assert 1 - c - F(".0335") ** 2 / F(".007") > F(".689")
    assert F(".06501") * F(".0335") / F(".007") - c < F(".162")
    val = 1 + F(".947") ** 2 * (
        c + F(".06501") ** 2 / F(".007") + F(".162") ** 2 / F(".689")
    )
    assert val < F("1.711")
    beta = F(14, 5)
    den = F(7, 20) - eps - c
    d0 = c * (s0 - eps_s)
    norm_low = (
        c + beta**2 * c**3 / 12 + (d0 - c) ** 2 / den + beta**2 * den**3 / 12
    ) / c
    assert norm_low > F("1.72")
    print("Row integrals, downward bounds", float(m), float(n))
    print("Variance upper and full norm lower", float(val), float(norm_low))
    print("Unlayered comparison checked.")


if __name__ == "__main__":
    main()
