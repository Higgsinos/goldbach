"""Independently check the simplex meshes, Gram entries, and polynomial moments."""

from itertools import product, permutations
from fractions import Fraction as F
from math import factorial
import verify_cross_moments as v
import verify_symmetric_witness as s
import verify_absolute_mass as u
from functools import lru_cache


if not __debug__:
    raise RuntimeError("run without -O")


def rawcuts(P, d, t):
    # Convolve the endpoint differences one marked coordinate at a time.
    h = {t: 1}
    for x in P:
        h2 = h.copy()
        for i, n in h.items():
            h2[i - x] = h2.get(i - x, 0) - n
        h = h2
    N = d - sum(P)
    cuts = {}
    for i, n in h.items():
        a = min(N, max(0, i))
        cuts[a] = cuts.get(a, 0) + n
    return {i: n for i, n in cuts.items() if n}


@lru_cache(maxsize=None)
def checkvertex(P, d):
    N = d - sum(P)
    rr = [rawcuts(P, d, t) for t in (d // 10, 2 * d // 5, 3 * d // 20)]
    pts = {0, N}
    for w in rr:
        pts.update(w)
        pts.update(N - x for x in w)
    pts = sorted(pts)
    g = [0] * 3
    integrals = [0] * 4
    b = [0] * 4
    for x, y in zip(pts, pts[1:]):
        a = [sum(coef for t, coef in row.items() if t >= y) for row in rr]
        rev = [sum(coef for t, coef in row.items() if t >= N - x) for row in rr]
        for i in range(3):
            g[i] += (y - x) * a[i]
        for k, (i, j) in enumerate([(0, 1), (0, 0), (2, 2), (0, 2)]):
            integrals[k] += (y - x) * a[i] * a[j]
            b[k] += (y - x) * a[i] * rev[j]
    z = [N] + g
    if len(P) == 3:
        z += integrals + b
    assert s.vertex(P, d) == z
    if len(P) == 3 and d == 240:
        r = v.vertex(P, d)
        assert (r[0], r[1], r[2], r[3], r[4], r[6], r[7]) == (
            N,
            g[0],
            g[1],
            integrals[1],
            integrals[0],
            b[1],
            b[0],
        )
        e = rr[1]
        bb = br = 0
        for x, y in zip(pts, pts[1:]):
            f = sum(z for t, z in e.items() if t >= y)
            rev = sum(z for t, z in e.items() if t >= N - x)
            bb += (y - x) * f * f
            br += (y - x) * f * rev
        assert r[5] == bb and r[8] == br
        if P[2] + P[1] < d:
            val = sum(F(d * d, (d - x) * (d - x - y)) for x, y, z in permutations(P))
            cand = v.sym(P, d)
            assert cand - 1 < val * 10**12 <= cand


def geometry(grid, D, d):
    seen = set()
    total = 0
    # Check cuts at all grid levels for each normal by using the extreme vertex values.
    vec = [
        x for x in product([-1, 0, 1], repeat=d) if any(x) and x > tuple(-t for t in x)
    ]
    for T, V in grid:
        C = tuple(sorted(T))
        assert C not in seen
        seen.add(C)
        for P in T:
            checkvertex(P, D)
        for v0 in vec:
            z = [sum(i * j for i, j in zip(v0, P)) for P in T]
            m0 = D // 20
            assert (min(z) // m0 + 1) * m0 >= max(z)
        if d == 3:
            a, b, c, e = T
            x, y, z = [[a0 - b0 for a0, b0 in zip(t, a)] for t in (b, c, e)]
            w = sum(
                x[i]
                * (y[(i + 1) % d] * z[(i + 2) % d] - z[(i + 1) % d] * y[(i + 2) % d])
                for i in range(3)
            )
        else:
            a, b, c = T
            w = (a[0] - b[0]) * (a[1] - c[1]) - (a[0] - c[0]) * (a[1] - b[1])
        assert abs(w) == V and V > 0
        total += V
    assert total * factorial(d) == D**d
    print(f"Mesh D={D}: checked {len(seen):,} cells and their vertex data.", flush=True)


def altquad(P, T):
    N = T - sum(P)
    C = 100 * T
    st = [
        (sum(x * b for x, b in zip(P, idx)), (-1) ** sum(idx))
        for idx in product((0, 1), repeat=3)
    ]
    cuts = {0, N}
    for t in (3 * T // 20, 7 * T // 20):
        for offset, _ in st:
            if 0 < t - offset < N:
                cuts.update([t - offset, N - t + offset])
    cuts = sorted(cuts)

    def vals(v):
        p = q = 0
        for x, eps in st:
            r = 4 * x + v
            p += eps * (r * 5 < 3 * T)
            q += eps * (r * 5 < 7 * T) * (141 * T - 70 * r)
        return p * C, q - p * 120 * T

    M = [0] * 2
    G = [0] * 6
    for x, y in zip(cuts, cuts[1:]):
        for j, w in [(1, 2), (2, -1), (3, 2)]:
            q = 4 * x + j * (y - x)
            a, b = vals(q)
            h, k = vals(4 * N - q)
            r = (y - x) * w
            M[0] += a * r
            M[1] += b * r
            t = (a - h, b - k, a + h, b + k)
            for i, (k1, k2) in enumerate(
                [(0, 0), (0, 1), (1, 1), (2, 2), (2, 3), (3, 3)]
            ):
                G[i] += t[k1] * t[k2] * r * N
    m0, m1 = M
    S = [4 * m0 * m0 // 3, 4 * m0 * m1 // 3, 4 * m1 * m1 // 3]
    return tuple(S + G[:3] + [x - y for x, y in zip(G[3:], S)])


def main():
    geometry(v.mesh(), 240, 3)
    geometry(s.triangles(200), 400, 2)
    geometry(s.tetra(40), 480, 3)
    cnt = 0
    ns, _ = u.nodes5()
    for tet, _ in v.mesh():
        w = u.affine_lower(tet, 240)
        for n, _ in ns:
            P = tuple(sum(i * j for i, j in zip(n, z)) for z in zip(*tet))
            T = 24 * 240
            rho = sum(
                F(T**3, (T - x) * (T - x - y) * (T - sum(P)))
                for x, y, z in permutations(P)
            )
            assert sum(i * j for i, j in zip(w, n)) <= rho * 24 * 10**12
            qtrue = altquad(P, T)
            assert qtrue == u.moment(P, T), (P, qtrue, u.moment(P, T))
            cnt += 1
    assert cnt == 31980 * 15
    print(f"Checked the residual Gram entries and density at {cnt:,} nodes.", flush=True)
    for D in [500, 720]:
        n = 0
        for tri, sg, m in v.triangles(D):
            pts = [
                tuple(b + sg * (i == j) for j, b in enumerate(tri)) for i in range(3)
            ]
            for k in [75, 175] if D == 500 else [72, 288]:
                w = [v.Xu(p, D, k) for p in pts]
                assert min(w) >= 0 and sum(w) == v.first(tri, sg, D, k)

            z = 0
            for i, j, k in product(range(3), repeat=3):
                z += (
                    pts[i][0]
                    * pts[j][1]
                    * pts[k][2]
                    * (1 + (i == j) + (i == k) + (j == k) + 2 * (i == j == k))
                )
            assert v.xyzbar(tri, sg) == z
            for cutoff in [75, 175] if D == 500 else [72, 288]:
                su = 0
                for i, j in [(0, 1), (0, 2), (1, 2)]:
                    p = [x + y for x, y in zip(pts[i], pts[j])]
                    su += sum(
                        (-1) ** sum(t)
                        * max(2 * cutoff - sum(r * h for r, h in zip(p, t)), 0) ** 2
                        for t in product((0, 1), repeat=3)
                    )
                assert 2 * v.second(tri, sg, D, cutoff) == su
            n += 1
        print(f"Triangle mesh D={D}: checked polynomial moments on {n:,} cells.", flush=True)


if __name__ == "__main__":
    main()
