"""Rational bounds used to check power lengths."""
from fractions import Fraction

PRIMES = (1_000_000_007, 1_000_000_009, 998_244_353, 4_294_967_291)


def log_bounds(x, terms=48):
    """Enclose ln(x) for x >= 1 by the atanh series and a geometric tail."""
    t = (Fraction(x) - 1) / (x + 1)
    if not 0 <= t < 1:
        raise ValueError("logarithm argument below one")
    y = t * t
    power, lower = 2 * t, Fraction(0)
    for j in range(terms):
        lower += power / (2 * j + 1)
        power *= y
    return lower, lower + power / ((2 * terms + 1) * (1 - y))


LN2 = log_bounds(2)
LN3 = log_bounds(3)
