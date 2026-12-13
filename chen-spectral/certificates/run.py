"""Run every certificate with assertions enabled and stop on failure."""

from fractions import Fraction as F
from pathlib import Path
from subprocess import run
import sys


CERTIFICATES = (
    "verify_cross_moments.py",
    "verify_absolute_mass.py",
    "verify_symmetric_witness.py",
    "verify_alternative_square.py",
    "verify_full_energy.py",
    "verify_spectral_geometry.py",
)


def check_margins():
    """Combine the rational bounds in Sections 10 through 13."""
    c, gamma = F(3, 20), F(3, 10)
    eps = F(1, 10**16)
    a, b, e = F(1, 10), F(2, 5) - eps, F(7, 20) - eps
    d = e + (e - c) * (F(1, 5) - F(7, 5) * e)
    slope = d / c - 1
    assert F("0.94") < slope < F(71, 75)

    # The rational mesh and its displacement allowance in Section 11.
    shift = F(2, 10**7)
    row = F("0.08448049") + F("0.04311362") + shift
    col = F("0.06925284") + shift
    net = c - row - gamma * col
    assert net > F("0.001627") > b * c / 37
    assert net / (2 * b * c) > F(1, 74)
    assert (b - a) * c / d > c

    # Substitute the second pair of enclosures from the Lean proof.
    row_lean, col_lean = F("0.12759715"), F("0.06925269")
    net_lean = c - row_lean - gamma * col_lean
    assert net_lean == F("0.001627043")
    assert net_lean - F("0.001646") < F("-0.000018")

    # The curvature and two sign intervals along the orthogonal direction.
    excess_min = F(153, 1000) / F(99, 100)
    excess_max = F("0.211")
    lower_g = F("0.036")
    assert excess_min == F(17, 110)
    assert (slope * lower_g) ** 2 / (2 * excess_max) > F("0.0027")
    assert c - excess_min / (1 + slope / 32) < -F("0.00010")
    left = c - excess_max - gamma * (1 - F("0.77190"))
    assert left == -F("0.12943")
    assert (left + 99 * net_lean) / 100 > F("0.00031")
    assert slope * lower_g - gamma * col_lean > F("0.013")
    print("Both count margins and the two sign intervals verified.")


def main():
    if not __debug__:
        raise RuntimeError("run without -O")

    directory = Path(__file__).resolve().parent
    for filename in CERTIFICATES:
        print(f"Running {filename}", flush=True)
        result = run([sys.executable, "-B", str(directory / filename)])
        if result.returncode:
            print(f"{filename} failed with exit code {result.returncode}", file=sys.stderr)
            return result.returncode

    check_margins()
    print(f"All {len(CERTIFICATES)} certificates passed.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
