#!/usr/bin/env python3
"""Exact checks for notes/fermat-prefix-finite-criterion.md.

Only the finite verification uses this file.  It deliberately keeps the
Fermat values and all prefix comparisons as integers or Fractions.
"""

from fractions import Fraction


def fermat(n: int) -> int:
    return (1 << (1 << n)) + 1


def prefix_hit(n: int, g: Fraction) -> bool:
    """Test n <=_2 g F_n by the defining integer cells."""
    numerator = g.numerator * fermat(n)
    denominator = g.denominator
    for suffix in range(numerator.bit_length() + 2):
        scale = 1 << suffix
        if n * scale * denominator <= numerator < (n + 1) * scale * denominator:
            return True
    return False


def sqrt2_prefix_hit(n: int) -> bool:
    """Test n <=_2 sqrt(2) F_n by squaring integer inequalities."""
    value = fermat(n)
    middle = 2 * value * value
    for suffix in range(value.bit_length() + 2):
        scale = 1 << suffix
        if (n * scale) ** 2 <= middle < ((n + 1) * scale) ** 2:
            return True
    return False


def normalize(g: Fraction) -> tuple[int, Fraction]:
    """Return j,c with g = 2^j c and 1 <= c < 2."""
    numerator, denominator = g.numerator, g.denominator
    j = 0
    while numerator % 2 == 0:
        numerator //= 2
        j += 1
    while denominator % 2 == 0:
        denominator //= 2
        j -= 1
    c = Fraction(numerator, denominator)
    while c >= 2:
        c /= 2
        j += 1
    while c < 1:
        c *= 2
        j -= 1
    return j, c


def safe_block(j: int, c: Fraction, L: int) -> bool:
    """Check the hypotheses (2) exactly for the small verification range."""
    a = c * (1 << L)
    t = a.numerator // a.denominator + 1
    reciprocal = 1 << (1 << (1 << L))
    return (
        (2 - c) * (1 << L) > 1
        and a < reciprocal
        and (1 << (1 << L)) + j >= L
        and t < (1 << (L + 1))
    )


def block_candidate(j: int, c: Fraction, L: int) -> int | None:
    """Return the candidate from (3), or None for the missing case."""
    del j
    a = c * (1 << L)
    t = a.numerator // a.denominator + 1
    delta_over_a = (Fraction(t) - a) / a
    lower = Fraction(1, 1 << (1 << (t - 1)))
    upper = Fraction(1, 1 << (1 << t))
    if delta_over_a > lower:
        return t - 1
    if delta_over_a <= upper:
        return t
    return None


def algebraic_cutoff(degree: int, derivative_bound: int) -> tuple[int, int]:
    """Return K and the least L satisfying (9)."""
    K = (derivative_bound - 1).bit_length()
    for L in range(1, 20):
        if (1 << (1 << L)) > degree * (1 << L) + K + 2:
            return K, L
    raise AssertionError("cutoff search range was too small")


def exact_safe_block_checks() -> int:
    multipliers = [
        Fraction(1),
        Fraction(3, 2),
        Fraction(5, 3),
        Fraction(7, 4),
        Fraction(11, 10),
        Fraction(17, 9),
        Fraction(1, 3),
        Fraction(100, 7),
    ]
    checks = 0
    for g in multipliers:
        j, c = normalize(g)
        for n in range(1, 13):
            L = n.bit_length() - 1
            if not safe_block(j, c, L):
                continue
            candidate = block_candidate(j, c, L)
            assert prefix_hit(n, g) == (candidate == n), (g, n, candidate)
            checks += 1
    return checks


def dyadic_single_hit_checks() -> int:
    checks = 0
    for q in range(4):
        for p in range(1 << q, 1 << (q + 1)):
            for j in range(-2, 3):
                g = Fraction(p, 1 << q)
                if j >= 0:
                    g *= 1 << j
                else:
                    g /= 1 << (-j)
                for L in range(q + 1, 4):
                    n = p * (1 << (L - q))
                    if n > 12:
                        continue
                    if (1 << (1 << L)) + j < L:
                        continue
                    assert prefix_hit(n, g), (p, q, j, L, n)
                    block = range(1 << L, 1 << (L + 1))
                    assert [m for m in block if m <= 12 and prefix_hit(m, g)] == [n], (
                        p,
                        q,
                        j,
                        L,
                        n,
                    )
                    checks += 1
    return checks


def main() -> None:
    safe_checks = exact_safe_block_checks()
    dyadic_checks = dyadic_single_hit_checks()
    K, L_alg = algebraic_cutoff(2, 6)
    assert (K, L_alg) == (3, 2)
    early_sqrt2 = [n for n in range(1, 4) if sqrt2_prefix_hit(n)]
    all_sqrt2 = [n for n in range(1, 13) if sqrt2_prefix_hit(n)]
    assert early_sqrt2 == [1]
    assert all_sqrt2 == [1, 5, 11]
    print(f"exact safe-block checks: {safe_checks}")
    print(f"dyadic single-hit checks: {dyadic_checks}")
    print(f"sqrt(2) algebraic cutoff: D=2 M=6 K={K} L_alg={L_alg}")
    print(f"sqrt(2) early hits below 4: {early_sqrt2}")
    print(f"sqrt(2) hits through 12: {all_sqrt2}")
    print("all exact checks passed")


if __name__ == "__main__":
    main()
