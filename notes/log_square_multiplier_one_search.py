#!/usr/bin/env -S uv run --script
# /// script
# requires-python = ">=3.11"
# dependencies = ["python-flint==0.9.0"]
# ///
"""Certified finite search for full decimal multiplier-one hits.

For k >= 0, the increasing branch of F^{-1}(k) is

    X_k = exp((1 + sqrt(1 + 4*k*log(10)))/2).

For the upper branch and every k >= 0, the only possible integer is
ceil(X_k).  Indeed X_k >= e, and on [X_k, X_k + 1] one has

    F'(x) >= 1 / ((X_k + 1)*log(10)) > log10(1 + 1/(X_k + 1)).

Thus F(X_k + 1) - log10(1 + 1/(X_k + 1)) > k, and F - lambda is increasing
on [e, infinity).  The script does not use a floating-point fractional-part
test.  Arb balls certify the integer extraction and then separate the two
endpoint inequalities

    0 <= F(n) - k < log10(1 + 1/n).

If the current precision does not separate an endpoint, it is doubled.  A
level is reported only after both the candidate and the hit/miss decision are
certified.  The k=0 upper-branch hit is n=3.  The separate n=1 hit is not a
branch level and is included in the total printed at the end.
"""

from __future__ import annotations

import argparse
import hashlib
import math
import sys
import time

from flint import arb, ctx


def initial_precision(k: int, guard: int) -> int:
    """Return a conservative starting precision in bits.

    The estimate only avoids needless retries.  Every decision below is still
    required to separate certified Arb endpoints, so an underestimate cannot
    affect the result.
    """

    # 2.303 > log(10) and 0.693 < log(2).  The resulting estimate bounds the
    # number of bits in X_k with ample slack for the usual range of k.
    bit_estimate = (1.0 + math.sqrt(1.0 + 9.212 * k)) / 1.386
    return max(256, math.ceil(bit_estimate) + guard)


def certify_level(k: int, guard: int, max_precision: int) -> tuple[bool, int, int]:
    """Certify the upper-branch candidate at level k.

    Return ``(hit, n, precision)``.  The returned n is the unique certified
    value of ceil(X_k).  A RuntimeError means that the requested precision cap
    was reached without a separated decision.
    """

    precision = initial_precision(k, guard)
    while precision <= max_precision:
        ctx.prec = precision
        log10 = arb.const_log10()
        x = ((1 + (1 + 4 * k * log10).sqrt()) / 2).exp()

        # ceil() is an Arb interval operation.  unique_fmpz succeeds only if
        # the resulting interval contains one integer, and the two endpoint
        # checks below certify that it is actually ceil(X_k).
        candidate = x.ceil().unique_fmpz()
        if candidate is None:
            precision *= 2
            continue

        n = int(candidate)
        if not (x.lower() > n - 1 and x.upper() <= n):
            precision *= 2
            continue

        log_n = arb(n).log()
        residual = (log_n * log_n - log_n) / log10 - k
        target_width = (arb(1) + arb(1) / arb(n)).log() / log10

        # All comparisons use outward-rounded endpoints.  The first branch
        # proves 0 <= residual < target_width.  The second proves the exact
        # complementary miss residual >= target_width.
        if residual.lower() >= 0 and residual.upper() < target_width.lower():
            return True, n, precision
        if residual.lower() >= target_width.upper():
            return False, n, precision

        precision *= 2

    raise RuntimeError(
        f"level k={k} remained unresolved through {max_precision} bits"
    )


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--max-k",
        type=int,
        default=1_000_000,
        help="certify every upper-branch level from k=0 through MAX_K",
    )
    parser.add_argument(
        "--guard",
        type=int,
        default=160,
        help="extra starting precision in bits before adaptive retries",
    )
    parser.add_argument(
        "--max-precision",
        type=int,
        default=16_384,
        help="abort a level after this many Arb bits",
    )
    parser.add_argument(
        "--progress-every",
        type=int,
        default=100_000,
        help="write progress to stderr after this many levels",
    )
    args = parser.parse_args()

    if args.max_k < 0:
        parser.error("--max-k must be nonnegative")
    if args.guard < 0:
        parser.error("--guard must be nonnegative")
    if args.max_precision < 256:
        parser.error("--max-precision must be at least 256")
    if args.progress_every <= 0:
        parser.error("--progress-every must be positive")

    start = time.perf_counter()
    hit_levels: list[int] = []
    hit_candidates: dict[int, int] = {}
    maximum_precision = 0
    terminal_candidate_digits = 0

    for k in range(args.max_k + 1):
        hit, n, precision = certify_level(
            k, args.guard, args.max_precision
        )
        maximum_precision = max(maximum_precision, precision)
        if k == args.max_k:
            terminal_candidate_digits = len(str(n))
        if hit:
            hit_levels.append(k)
            hit_candidates[k] = n

        if (k + 1) % args.progress_every == 0 or k == args.max_k:
            elapsed = time.perf_counter() - start
            print(
                f"certified_through={k} hits={len(hit_levels)} "
                f"elapsed_seconds={elapsed:.3f}",
                file=sys.stderr,
            )

    encoded_levels = ",".join(str(k) for k in hit_levels).encode()
    digest = hashlib.sha256(encoded_levels).hexdigest()
    last_level = hit_levels[-1]
    last_candidate = hit_candidates[last_level]

    print(f"certified_k_range=0..{args.max_k}")
    print(f"upper_branch_hit_count={len(hit_levels)}")
    print("separate_n1_hit_count=1")
    print(f"total_known_hits_in_report={len(hit_levels) + 1}")
    print(f"first_upper_branch_hit={hit_levels[0]}")
    print(f"last_upper_branch_hit={last_level}")
    print(f"last_hit_candidate_digits={len(str(last_candidate))}")
    print(f"candidate_digits_at_max_k={terminal_candidate_digits}")
    print(f"maximum_precision_bits={maximum_precision}")
    print(f"hit_levels_sha256={digest}")
    print("hit_levels=" + ",".join(str(k) for k in hit_levels))


if __name__ == "__main__":
    main()
