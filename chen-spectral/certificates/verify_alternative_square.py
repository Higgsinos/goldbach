"""Check the cost of the comparison using the additional square at length 11/50."""

from fractions import Fraction as F
from math import isqrt

from verify_cross_moments import lowX, marked, up

if not __debug__:
    raise RuntimeError("run without -O")


def positive_part(A, B, C, den):
    # For an upper Gram envelope M of a cell, use
    # inf_{t>0} (t*M11+2*M12+M22/t)/4.
    assert A >= 0 and C >= 0 and A * C >= B * B and den > 0
    if not A * C:
        return 0
    return up(isqrt(A * C) + 1 + B, 2 * den)


def main():
    three = lowX(720, positive_part)
    high, _ = marked(positive_part)
    total = three + high
    assert three < F("0.14017") and high < F("0.07020")
    assert total < F("0.21037") < F(11, 50)
    for name, value in (
        ("layer 3", three),
        ("layers 5+", high),
        ("total upper", total),
    ):
        print("%-15s %.11f" % (name, float(value)))
    print("Additional square moment suffices for the alternative comparison.")


if __name__ == "__main__":
    main()
