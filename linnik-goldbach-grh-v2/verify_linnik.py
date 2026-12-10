"""Reproduce the interval bounds in linnik-proof.md using only the standard library."""

from decimal import Decimal as D, FloatOperation, ROUND_CEILING, ROUND_FLOOR
from decimal import getcontext, localcontext
from fractions import Fraction as F
from functools import cache
from math import ceil, factorial, gcd


getcontext().prec = 36
getcontext().traps[FloatOperation] = True


class Interval:
    """Closed Decimal intervals; arithmetic and elementary functions enclose the result."""

    def __init__(self, a, b=None):
        self.lo, self.hi = D(a), D(a if b is None else b)
        assert self.lo <= self.hi

    def __add__(self, other):
        other = iv(other)
        with localcontext(rounding=ROUND_FLOOR):
            lo = self.lo + other.lo
        with localcontext(rounding=ROUND_CEILING):
            hi = self.hi + other.hi
        return Interval(lo, hi)

    __radd__ = __add__

    def __neg__(self):
        return Interval(self.hi.copy_negate(), self.lo.copy_negate())

    def __sub__(self, other):
        return self + (-iv(other))

    def __rsub__(self, other):
        return iv(other) + (-self)

    def __mul__(self, other):
        other = iv(other)
        corners = [(x, y) for x in (self.lo, self.hi) for y in (other.lo, other.hi)]
        with localcontext(rounding=ROUND_FLOOR):
            lo = min(x * y for x, y in corners)
        with localcontext(rounding=ROUND_CEILING):
            hi = max(x * y for x, y in corners)
        return Interval(lo, hi)

    __rmul__ = __mul__

    def __truediv__(self, other):
        other = iv(other)
        assert not other.lo <= 0 <= other.hi
        with localcontext(rounding=ROUND_FLOOR):
            lo = D(1) / other.hi
        with localcontext(rounding=ROUND_CEILING):
            hi = D(1) / other.lo
        return self * Interval(lo, hi)

    def __rtruediv__(self, other):
        return iv(other) / self

    def square(self):
        a, b = sorted((self.lo.copy_abs(), self.hi.copy_abs()))
        with localcontext(rounding=ROUND_FLOOR):
            lo = D(0) if self.lo <= 0 <= self.hi else a * a
        with localcontext(rounding=ROUND_CEILING):
            hi = b * b
        return Interval(lo, hi)

    def power(self, exponent):
        assert self.lo >= 0 and exponent >= 0
        return product(self for _ in range(exponent))

    def ln(self):
        return Interval(self.lo.ln().next_minus(), self.hi.ln().next_plus())

    def exp(self):
        return Interval(self.lo.exp().next_minus(), self.hi.exp().next_plus())

    def sqrt(self):
        assert self.lo >= 0
        lo = self.lo.sqrt().next_minus() if self.lo else D(0)
        return Interval(lo, self.hi.sqrt().next_plus())


def iv(x):
    if isinstance(x, Interval):
        return x
    if isinstance(x, F):
        return Interval(x.numerator) / x.denominator
    return Interval(x)


def atan_inverse(q):
    total = sum(F((-1) ** j, (2 * j + 1) * q ** (2 * j + 1)) for j in range(25))
    previous = total - F(1, 49 * q ** 49)
    return Interval(iv(previous).lo, iv(total).hi)


PI = 16 * atan_inverse(5) - 4 * atan_inverse(239)
LN2 = iv(2).ln()
H17 = 4 * 10**18 + (2**18 - 2) * 2**61
SIEVE_LIMIT = D("7.37")
SIEVE_SCALE = 1 << 44
MINOR_COEFFICIENT = 14
TAIL_START = 120


@cache
def cosine(turns):
    turns = abs((turns + F(1, 2)) % 1 - F(1, 2))
    u = (2 * PI * turns).square()
    acc = iv(0)
    for j in range(18, -1, -1):
        acc = F((-1) ** j, factorial(2 * j)) + u * acc
    err = iv(F(4 ** 38, factorial(38))).hi
    return acc + Interval(err.copy_negate(), err)


def convolution_bounds():
    """Integrate the positive envelopes for the minor and major zero terms."""
    a = iv(2).exp()
    b = iv("1.000001")
    d0 = (2 * PI * iv(1).exp()).ln()
    minor, major = iv(0), iv(0)
    mesh = 128
    for j in range(32 * mesh):
        l, u = F(j, mesh), F(j + 1, mesh)
        center = (u + l) / 2
        cos_lo = (cosine(center) - PI / mesh).lo
        distance = min(abs(l - 1), abs(u - 1)) if not l <= 1 <= u else 0
        den = iv(1)
        for d in (l, distance, l + 1):
            den = den * (iv(4) + (2 * PI * d).square()).sqrt()
        mass = 4 * PI.square() * (a.square() + 1 - 2 * a * cos_lo).sqrt() / (den * mesh)
        s = (1 + (PI * (b + u)).square()).sqrt()
        log_scale = (3 * (2 * s + 1)).ln()
        alpha = (F(1, 2) + (log_scale - d0) / 54) / PI
        const = iv("0.91") * (F(1, 2) + log_scale / 54) + iv("13.788") / 54
        coset = max((alpha + const).hi, (alpha * s.sqrt() + const / s.sqrt()).hi)
        minor = minor + mass * coset * PI.sqrt() / 2
        maj_here = PI.sqrt() * (
            ((iv("3.35") + iv("0.63") * u).sqrt() / PI + iv("0.33") / iv(5).sqrt())
            * (F(1, 4) + (26 + 5 * iv(u)).ln() / 54)
            + iv(7) / (54 * iv(5).sqrt())
        )
        major = major + mass * maj_here

    # For t >= 32 each envelope (including its square-root-of-pi factor)
    # is <= 2 + 2 sqrt(t) + t/5; K(t) <= 3/(4 t^3).
    tail = F(3, 2) * (iv(F(1, 32**2)) + iv(F(4, 3 * 32)) / iv(32).sqrt() + F(1, 5 * 32))
    assert (minor + tail).hi < D("2.724178")
    assert (major + tail).hi < D("1.751941")
    print("Zero convolution bounds:", upper_decimal((minor + tail).hi),
          upper_decimal((major + tail).hi), flush=True)


def sieve(limit):
    factors = [[] for _ in range(limit + 1)]
    for p in range(2, limit + 1):
        if not factors[p]:
            for j in range(p, limit + 1, p):
                factors[j].append(p)
    return factors


def product(values):
    result = 1
    for value in values:
        result *= value
    return result


def upper_decimal(x):
    return x.quantize(D("0.000001"), rounding=ROUND_CEILING)


def slab_cells(length, scale, first_n, count):
    """Integer endpoints for the half-open, equal-width cells of a dyadic slab."""
    endpoints = [max(first_n, ceil(F(2**length * (count + j), count) / scale))
                 for j in range(count + 1)]
    assert all(a < b for a, b in zip(endpoints, endpoints[1:]))
    return list(zip(endpoints, endpoints[1:]))


@cache
def sieve_entries(level):
    """Fixed-point lower g(d) and upper d*g(d) for odd squarefree d."""
    factors = sieve(level - 1)
    entries = []
    for d in range(1, level, 2):
        ps = factors[d]
        if product(ps) == d:
            denominator = product(p - 2 for p in ps)
            entries.append((d, SIEVE_SCALE // denominator,
                            (SIEVE_SCALE * d + denominator - 1) // denominator))
    return entries


@cache
def sieve_row(level, gap):
    shift = (1 << gap) - 1
    lower = upper = 0
    for d, a, b in sieve_entries(level):
        if gcd(shift, d) == 1:
            lower += a
            upper += b
    return lower, upper


@cache
def pair_sieve_coefficients(correlations, level):
    """Coefficients of log(N) * (a + b/sqrt(N)) + c*log(N)^2/N."""
    main = iv(correlations[0]) / 2
    error = iv(0)
    for gap, weight in enumerate(correlations[1:], 1):
        lower, upper = sieve_row(level, gap)
        main += iv(weight * F(SIEVE_SCALE, lower))
        error += iv(weight * F(upper, lower)**2)
    progression = iv("3.78") * 2 * iv(level).ln() + 10
    return main, F(8, 3) * progression * error, iv(F(4 * level, 3))


def pair_bound(correlations, lo, hi, level):
    assert level**4 <= lo
    main, error, small = pair_sieve_coefficients(correlations, level)
    ell = iv(hi).ln()
    return (ell * (main + error / iv(lo).sqrt())
            + small * ell.square() / lo + iv("0.000001")).hi


def sieve_tail(ell, romanov, diagonal):
    main = romanov * ell / (iv("1.3197") * F(128, 175) * (ell / 5 - iv("0.16")))
    error = iv("0.419").square() * iv("1.512") * ell.square() * (-ell / 10).exp() / 12
    small = ell.square() * (-4 * ell / 5).exp() / 3
    return main + error + small + diagonal


def equal_tail_pair():
    ell = (TAIL_START + 3) * LN2
    diagonal = ((TAIL_START + 4) * LN2 / (2 * TAIL_START)) * (
        1 + F(8, 3) * (iv("3.78") * iv(3).ln() + 10) * (-ell / 2).exp())
    return sieve_tail(ell, iv("1.279"), diagonal).hi


def scalar_bounds():
    """Check scalar endpoint comparisons in Sections 1 and 2."""
    assert (8 * 110217)**4 < H17 < 2**79
    assert (4 * 14263)**5 < H17 and 2**78 < H17
    ell = iv("54.75")
    assert iv(H17).ln().lo > ell.hi
    assert (iv(2) - 8 / (5 * PI.sqrt())).hi < D("1.1")
    assert (F(12, 5) * PI.square()).hi < 24
    assert (iv(11) / PI + iv("0.247") * F(55, 50)).hi < D("3.78")
    zero_constant = (
        11 / PI * (5 / (2 * PI)).ln()
        + F(55, 50) * (iv("0.247") * (iv(5).ln() + F(1, 2)) + iv("6.894"))
    )
    assert zero_constant.hi < 8
    gamma_lower = sum(F(1, n) for n in range(1, 1001)) - iv(1000).ln() - F(1, 2000)
    assert gamma_lower.lo > D("0.5772")
    harmonic_loss = LN2 - iv("0.5772") + F(1, 14263) + iv("409.6") / (14263 * iv(F(128, 175)))
    assert harmonic_loss.hi < D("0.16")

    diagonal = (79 * LN2 / 150) * (
        1 + F(8, 3) * (iv("3.78") * iv(3).ln() + 10) * (-ell / 2).exp()
    )
    assert diagonal.hi < D("0.366")
    sieve_main = iv("1.279") * ell / (iv("1.3197") * F(128, 175) * (ell / 5 - iv("0.16")))
    sieve_error = F(4, 3) * iv("0.419").square() / 16 * iv("1.512") * ell.square() * (-ell / 10).exp()
    small_prime_error = ell.square() * (-4 * ell / 5).exp() / 3
    assert (sieve_main + sieve_error + small_prime_error + iv("0.366")).hi < SIEVE_LIMIT

    assert (4 * (1 + ell / (2 * iv(3).ln())).sqrt() / ell).hi < D("0.38")
    assert ((1 + ell / iv(3).ln()).sqrt() / (2 * PI * ell)).hi < D("0.38")
    assert (iv("3.135").square() * F(4, 3)).hi < MINOR_COEFFICIENT
    major_error_sq = iv("14.1") * ell.square() * (-ell / 2).exp()
    assert (2 * ((ell / 8 + iv("1.5")) * major_error_sq).sqrt() + major_error_sq).hi < D("0.002")
    assert (2 * ell.square() * (-ell / 2).exp() / PI).hi < D("0.00000001")
    assert (4 / (15 * PI.square() * iv(F(24, 25)).square() * 5**5)).hi < D("0.00001")


def order(q):
    if q == 1:
        return 1
    a, period = 2 % q, 1
    while a != 1:
        a, period = 2 * a % q, period + 1
    return period


def arithmetic_bounds(min_length=76, power=18):
    factors = sieve(5000)
    ps = [p for p in range(3, 5001, 2) if factors[p] == [p]]
    p0 = product(1 - F(1, (p - 1) ** 2) for p in ps)
    assert p0 * (1 - F(1, 4999)) > F(13197, 20000)
    b0 = iv(product(1 + F(1, (p - 1) ** 2) for p in ps)) * iv(F(1, 4999)).exp()
    b1 = product(1 + 2 * iv(p).sqrt() / (p * (p - 1)) for p in ps if p <= 3000)
    assert (b1 * (6 / iv(2999).sqrt()).exp()).hi < D("3.5")
    pref = [iv(0) for _ in range(5001)]
    data = {}
    for q in range(1, 5001):
        fs = factors[q]
        pref[q] = pref[q - 1]
        if not q & 1 or q != product(fs):
            continue
        phi = product(p - 1 for p in fs)
        pref[q] = pref[q] + F(1, phi**2)
        if q <= 2000:
            data[q] = (phi, product(p - 2 for p in fs), order(q))

    # Romanov order bound and an absolute (not signed) Ramanujan tail.
    r0 = sum(F(1, pstar * ep) for _, pstar, ep in data.values())
    tail = (iv("1.93656") - r0) * b0
    for q, (phi, _, ep) in data.items():
        tail += (b0 - pref[min(5000, 110217 // q)]) / (phi * ep)
    assert tail.hi < D("0.015075")

    # Select the odd squarefree moduli q <= 105 with order at most 40.
    main2 = F(0)
    tails = F(0)
    selected_power = iv(0)
    for q, (phi, _, ep) in data.items():
        if q > 105 or ep > 40:
            continue
        tails += F(1, phi)
        fs = factors[q]
        csum = sum(product((p - 1) if (pow(2, j, p) == 1) else -1 for p in fs) for j in range(ep))
        main2 += F(csum, ep * phi**2)
        if q == 1:
            continue
        for r in range(1, q):
            if gcd(r, q) != 1:
                continue
            turns = [F(r * pow(2, j, q) % q, q) for j in range(ep)]
            re = sum(cosine(v) for v in turns) / ep
            im = sum(cosine(v - F(1, 4)) for v in turns) / ep
            radius = iv(min(D(1), (re.square() + im.square()).sqrt().hi))
            radius += (1 - radius) * F(ep - 1, min_length)
            # Bound beta perturbation for |N beta| <= 2.
            cap = min(D(1), (radius + PI / min_length).hi)
            selected_power += iv(cap).power(power) / phi**2

    beta_tail_2 = 4 / (15 * PI.square() * iv(F(3, 4)).square() * 32)
    selected_power += (tails - 1) * beta_tail_2
    full_core2 = main2 - tails * PI.square() / (36 * min_length)
    trunc_mass = tails * 4 / (15 * PI.square() * iv(F(24, 25)).square() * 5**5)
    diag = LN2 / 8 + (iv("1.5") - LN2) / min_length
    assert (iv("0.64") + iv("0.71") / 2 + 7 / iv(110217).sqrt().sqrt()).hi < D("1.5")
    major_err = iv("0.002")
    upper_major = 1 + selected_power + diag + iv("1.279") + tail - full_core2 + major_err
    c_lower2 = full_core2 - trunc_mass - major_err
    print(f"Power {power}: major upper = {upper_decimal(upper_major.hi)}, "
          f"major quadratic lower = {c_lower2.lo.quantize(D('0.000001'), rounding=ROUND_FLOOR)}",
          flush=True)
    return upper_major.hi, c_lower2.lo


DIRS = [(1, 0, 1), (24, 7, 25), (4, 3, 5), (7, 24, 25),
        (0, 1, 1), (-7, 24, 25), (-4, 3, 5), (-24, 7, 25), (-1, 0, 1)]
DIRS += [(p, -q, r) for p, q, r in DIRS[-2:0:-1]]
WEIGHTS = [F(72, 100), F(8, 100), F(2, 100)] + [F(8, 1100)] * 11 + [F(2, 100), F(8, 100)]
assert all(p*p + q*q == r*r for p, q, r in DIRS)
assert sum(WEIGHTS) == 1


def transfer(end, bits=10, start=75):
    grid = [
        ["0.8", "0.9", "1", "1.1", "1.2", "1.3", "1.4", "1.5", "1.6", "1.8", "2"],
        ["0.85", "1", "1.15", "1.3", "1.45", "1.6", "1.9"],
        ["1.0", "1.2", "1.4", "1.6", "1.8", "2", "2.3"],
        ["1.4", "1.8", "2.2", "2.6", "3", "3.4"],
        ["1.8", "2.2", "2.6", "3", "3.4", "3.8", "4.2"],
    ]
    size = 1 << bits
    nxt = [2 * j % size for j in range(size)]
    rows = {k: [[] for _ in range(9)] for k in range(start, end + 1)}
    trig = [(cosine(F(j, size)), cosine(F(j, size) - F(1, 4))) for j in range(size + 1)]
    extra = PI.square() / (2 * size**2)
    for m, (p, q, r) in enumerate(DIRS[:9]):
        point = [((p * co + q * si) / r).hi for co, si in trig]
        top = [min(D(1), (iv(max(x, y)) + extra).hi) for x, y in zip(point, point[1:])]
        for text in grid[min(m, 4)]:
            t = D(text)
            with localcontext(rounding=ROUND_CEILING):
                w = [(iv(t) * c).exp().hi / D(2) for c in top]
                u = [D(1)] * size
                for ell in range(1, end + 1):
                    u = [wj * (u[i] + u[i + 1]) for wj, i in zip(w, nxt)]
                    if start <= ell < end:
                        rows[ell][m].append((t, (sum(u) / size).ln().next_plus(), None))
                v = u
                for _ in range(24):
                    v = [wj * (v[i] + v[i + 1]) for wj, i in zip(w, nxt)]
                    s = max(v)
                    v = [x / s for x in v]
                lam = max(wj * (v[i] + v[i + 1]) / x for wj, i, x in zip(w, nxt, v))
                anchor = max(x / y for x, y in zip(u, v)) * (sum(v) / size)
                rows[end][m].append((t, anchor.ln().next_plus(), lam.ln().next_plus()))
    return rows


def radius_squared(caps):
    poly = [(F(-1), F(-1)), (F(1), F(-1)), (F(1), F(1)), (F(-1), F(1))]
    for (p, q, r), cap in zip(DIRS, caps):
        clipped = []
        for (a, b), (c, d) in zip(poly, poly[1:] + poly[:1]):
            x, y = p * a + q * b - r * cap, p * c + q * d - r * cap
            if x <= 0:
                clipped.append((a, b))
            if (x < 0 < y) or (y < 0 < x):
                t = x / (x - y)
                clipped.append((a + t * (c - a), b + t * (d - b)))
        poly = clipped
    return min(F(1), max(a * a + b * b for a, b in poly))


def layers(ell, rows, upper_n, tail=False):
    upper_log = iv(upper_n).ln()
    log_s = iv(MINOR_COEFFICIENT).ln() + upper_log / 2 + 2 * upper_log.ln()
    log_step = LN2 / 2 + 2 * (1 + LN2 / upper_log).ln()
    radii, rates = [], []
    old = [F(0)] * 16
    weight_logs = [iv(w).ln() for w in WEIGHTS]
    for j in range(54):
        s = F(-22, 5) + j * F(11, 50)
        rates.append((iv(-s).exp()).hi)
        caps = []
        for m, log_w in enumerate(weight_logs):
            choices = []
            for t, log_j, log_lam in rows[min(m, 16 - m)]:
                cap = ((log_s + s - log_w + log_j) / (t * ell)).hi
                if tail:
                    cap = max(cap, ((log_step + log_lam) / t).hi)
                choices.append(cap)
            cap = min(choices)
            with localcontext(rounding=ROUND_CEILING):
                cap = int((cap * 100000).to_integral_value()) if cap < 1 else 100000
            caps.append(max(old[m], F(cap, 100000)))
        radii.append(radius_squared(caps))
        old = caps
    radii.append(F(1))
    return radii, rates


def fpow(r2, k):
    base = iv(r2 ** (k // 2))
    return base * iv(r2).sqrt() if k % 2 else base


def minor_budget(radii, rates, power, lower2, upper_pair):
    check = []
    for k in range(22):
        h = min(D(1), fpow(radii[k], power - 2).hi)
        env = []
        for rad in radii[k:]:
            bound = fpow(rad, power) - h * iv(rad)
            env.append(Interval(max(D(0), bound.lo), max(D(0), bound.hi)))
        exc = sum(iv(rate) * (b - a) for rate, a, b in zip(rates[k:], env[:-1], env[1:]))
        budget = h * (iv(upper_pair) - lower2) + exc
        check.append((budget.hi, h, exc.hi))
    return min(check)


def check_slabs(power, upper_major, lower2, rows):
    start = 76 if power == 18 else 75
    results = []
    for ell in range(start, TAIL_START + 1):
        tail = ell == TAIL_START
        count = 1 if tail or ell == 75 else 4 if ell <= 90 else 2
        cells = slab_cells(ell, F(1, 8), 2**79 if power == 18 else H17 + 1, count)
        correlations = tuple(F(ell - s, ell**2) for s in range(ell))
        levels = (44000, 64000, 80000, 100000) if ell <= 80 else (80000, 100000, 160000)
        budgets = []
        for lo, hi in cells:
            upper_pair = (equal_tail_pair() if tail else
                          min([SIEVE_LIMIT] +
                              [pair_bound(correlations, lo, hi, z) for z in levels if z**4 <= lo]))
            radii, rates = layers(ell, rows[ell], hi, tail)
            minor, h, exception = minor_budget(radii, rates, power, lower2, upper_pair)
            if power == 18:
                epsilon = (2 * PI.square() / 3) * (F(3, 16 * ell) + F(9, 2 * ell**2)) + iv("0.00000001")
                loss = 4 * epsilon
            else:
                c = iv(F(1, 8) if tail else F(2**ell, lo))
                shift = (2 * PI.square() / 3) * c.square() * (
                    F(4 * power, 3 * ell) + F(4 * power * (power - 1), ell**2)
                )
                loss = shift + iv("0.00001")
            budget = iv(minor) + upper_major - 1 + loss
            budgets.append((budget.hi, h, exception, upper_pair))
        result = max(budgets)
        label = f"L >= {ell}" if tail else f"L = {ell}"
        print(f"{power:2d}, {label:8s}: budget <= {upper_decimal(result[0])}, "
              f"h <= {upper_decimal(result[1])}, X <= {upper_decimal(result[2])}, "
              f"C_pair <= {upper_decimal(result[3])}; "
              f"cells: {', '.join(str(upper_decimal(b[0])) for b in budgets)}", flush=True)
        results.append((result[0], ell))

    worst = max(results[:-1])
    tail_budget = results[-1][0]
    assert 0 <= tail_budget <= worst[0] < 1
    print(f"{power}: worst finite budget <= {upper_decimal(worst[0])} at L = {worst[1]}; "
          f"uniform tail <= {upper_decimal(tail_budget)}", flush=True)


def main():
    scalar_bounds()
    convolution_bounds()
    major18, lower2 = arithmetic_bounds()
    major17, lower2_17 = arithmetic_bounds(75, 17)
    rows = transfer(TAIL_START)
    check_slabs(18, major18, lower2, rows)
    check_slabs(17, major17, lower2_17, rows)
    print("All interval inequalities verified.")


if __name__ == "__main__":
    main()
