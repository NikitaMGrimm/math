# Optional Mathlib workspace

This workspace is separate from the zero-dependency project in [../lean](../lean).
Its [Lake file](lakefile.toml) fetches Mathlib through Git and pins it to the
`v4.20.0` tag. The matching Lean toolchain is recorded in
[lean-toolchain](lean-toolchain).

From this directory, run the following with the repository's Lean 4.20.0
installation.

```sh
export ELAN_HOME=/home/nikita/.elan
export PATH="$ELAN_HOME/bin:$PATH"
lake update
lake build
```

[AnalysisExamples.lean](AnalysisExamples.lean) imports `Mathlib` and proves
`real_prefix_cell_iff_log`. It identifies the positive real cell

```text
a * b^k ≤ x < (a + 1) * b^k
```

with its logarithmic interval. In the paper's notation, setting `a = T`,
`b = B`, and `x = gU_n` gives the logarithmic form of its cell condition when
these quantities are positive. The result is only the local analytic order
calculation. It does not formalize
the paper's digit maps, integer block enumeration, floor-output construction,
the transition parameter `log_a B`, return-time or density arguments,
irrational phase dynamics, Hausdorff gauge laws, or asymptotic error estimates.
It also assumes positive `a`, `b`, and `x`, so zero outputs and the discrete
endpoint arithmetic used to remove a floor remain outside this lemma.

[AnalysisExamplesTest.lean](AnalysisExamplesTest.lean) checks an interior point,
the included lower endpoint, and exclusion of the upper endpoint. The zero-
dependency project remains independent and can be checked with
`cd ../lean && lake build`.

[BernoulliDenominators.lean](BernoulliDenominators.lean) compares Mathlib's
reduced denominators of `B_(2n)` with the finite von Staudt--Clausen product
for ranks one through twelve using reproducible `native_decide` checks. These
are finite computations and do not establish the general von Staudt--Clausen
theorem. The existing project remains independent and can be checked with
`cd ../lean && lake build`.
