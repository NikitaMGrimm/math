# Paper 12 · Missing decimal lengths and their first differences

The first gap of 16 in A342363 is the 97th difference, from 628 to 644. The Lean theorems below start with the decimal and binary digit lists of the **same positive integer**. They prove a generic digit-prefix cell equivalence, an exact test for a missing length, the three first-return intervals, infinitude of each gap, nonperiodicity, and the natural density of the missing lengths. The source is the missing-length part of Section 1 of [*Cross-base prefix words*](../preprints/cross-base-prefix-words/cross-base-prefix-words.tex).

The reusable exact-cell extensions are in [PrefixCells](Paper12/PrefixCells.lean), and the elementary-versus-analysis plan is in [ROADMAP.md](ROADMAP.md).

## Paper 3 exact power-sum core

[RothPowerSums.lean](RothPowerSums.lean) formalizes the elementary identities used by the power-sum and shifted-ratio sections of [*Rational approximation to power-sum quotients and simultaneous recurrence*](../preprints/roth-power-sums-recurrence/roth-power-sums-recurrence.tex). It covers two-root power sums and their second-order recurrence over `Nat` and `Int`, degree-two and degree-three binomial expansions, the finite geometric factorization of `a^n - 1`, strict base monotonicity of that geometric sum, and the resulting cross-multiplied inequality for shifted power ratios.

[RothPowerSumsCheck.lean](RothPowerSumsCheck.lean) checks concrete instances for the roots `2` and `3`, including the shifted-ratio inequality. The module stops at exact integer identities and finite inequalities. Roth estimates, the Subspace Theorem, logarithmic forms, approximation exponents, recurrence dimensions, and real analysis remain outside this zero-dependency core.

## Paper 14 finite core

[Paper14.lean](Paper14.lean) defines Pascal's triangle and factorial tails over `Nat`. It proves the Pascal recurrence, vanishing above the diagonal, edge values, row symmetry, the factorial tail decomposition, and half-open prefix-cell endpoint and symmetry identities. [Paper14Check.lean](Paper14Check.lean) certifies selected entries from rows 8 and 10 in decimal and binary cells. The scope is finite arithmetic over natural numbers. Asymptotic row counts, discrepancy, and analytic number theory remain outside the development.

## Paper 5 elementary integer core

[Paper5.lean](Paper5.lean) formalizes the integer algebra used by the hyperbolic-toral-Fourier-targets paper. `Matrix2` is an explicit integer 2 by 2 matrix with natural powers, determinant, trace, multiplication associativity, determinant multiplicativity, determinant powers, trace cyclicity for two factors, the Cayley–Hamilton identity, and the induced second-order power recurrence. `Vector2` and `Matrix2.orbit` record the integer lattice action, and the cat matrix gives coordinate recurrences for its forward orbit. [Paper5Check.lean](Paper5Check.lean) checks concrete cat powers, determinants, orbit values, and recurrence instances. `Paper5Check` is included in the default zero-dependency Lake build.

The formalized scope ends with exact integer identities and finite recurrence calculations. The paper's hyperbolicity, eigenvalue estimates, toral shrinking-target dynamics, oscillatory integrals, Fourier decay, measure constructions, and Hausdorff or Fourier dimension statements remain outside this module.

## Prime-prefix exact cluster

The selected OEIS-related cluster is the prime-prefix chain definitions and elementary comparable-pair identities. It has the strongest exact payoff among the available choices because the core statements are finite word and integer identities. The Bernoulli denominator density profile and the Fermat count reduction require analytic distribution arguments that remain informal.

[PrimePrefix.lean](PrimePrefix.lean) defines the finite trial-division prime predicate, the proper word-prefix relation, and the prime-prefix relation. It proves the exact cell and append criteria, uniqueness of the suffix length and remainder, quotient/remainder recovery, composition of appended blocks, strict partial-order behavior, and prime-pair transitivity. Analytic estimates for comparable prime-pair counts, width deficits, and chain heights remain informal.

[PrimePrefixCheck.lean](PrimePrefixCheck.lean) contains concrete decimal checks for the chain (3\prec_{10}31\prec_{10}313), the append composition law, and the quotient/remainder criterion. The focused target is included in the default Lake build.

## Prime-factor and radical finite core

[PrimeRadical.lean](PrimeRadical.lean) formalizes the finite Paper 17 layer over `Nat`. `primeFactors` is a bounded, duplicate-free list with an exact membership theorem for prime divisibility. `radical` is its finite support product, and `Squarefree` is characterized by the absence of prime-square divisors. `radicalStrictPrefix_iff_cell` and `radicalStrictPrefix_iff_append` reduce strict radical prefixes to the same half-open integer cells used by the other prefix modules. [PrimeRadicalCheck.lean](PrimeRadicalCheck.lean) checks support, radical, squarefree, and decimal `R(100)=10` certificates. Prime-distribution asymptotics, smooth cofactors, density, and real analysis remain outside this module. The focused target is included in the default Lake build.

## Bernoulli denominator and phase exact cluster

[BernoulliPrefixes.lean](BernoulliPrefixes.lean) formalizes the integer layer of the Bernoulli-prefix note. `phaseCell` and `phaseHit` encode a fixed positive rational multiplier `p/q`, a denominator prefix `d`, and the half-open suffix cell. `phase_hit_iff_prefix` identifies this cell test with the ordinary base-`b` prefix of `floor (p*n/q)`, while `phase_cell_lower_boundary`, `phase_cell_upper_boundary`, and `phase_cell_exponent_unique` record the endpoint convention and exponent uniqueness.

The same module defines the finite von Staudt--Clausen support and product. It proves the support characterization, the cutoff bound for positive ranks, divisibility by six, the first six product values, and periodicity of every finite prime truncation under the least-common-multiple period. [BernoulliPrefixesCheck.lean](BernoulliPrefixesCheck.lean) exercises these results with concrete binary and decimal cells, boundary equalities, denominator products, and periods. Both targets are included in the default zero-dependency Lake build.

[BernoulliDenominators.lean](../lean-mathlib/BernoulliDenominators.lean) uses Mathlib's rational Bernoulli numbers to check that the reduced denominator of `B_(2n)` equals the finite von Staudt--Clausen product for the first twelve positive ranks. These finite checks do not establish the general identification of the actual Bernoulli denominator with this product.

The analytic claims from [bernoulli-denominator-prefixes.md](../notes/bernoulli-denominator-prefixes.md) remain informal. These include the shifted-prime tail estimate and the resulting natural densities of denominator tuples, Euler's Bernoulli evaluation with the Stirling and zeta error bounds, factorial-phase equidistribution on progressions, the displacement estimate for fixed shifts, the single-hit density law, the continuous periodic profile for simultaneous hits, its nonconstancy, and the accumulation-interval conclusion.

## Reproduce

Use the Lean toolchain pinned in [lean-toolchain](lean-toolchain). Lake's [package manifest](lake-manifest.json) lists zero external packages. With the persistent installation at `/home/nikita/.elan/bin`, run from this directory

```sh
export PATH="/home/nikita/.elan/bin:$PATH"
lake clean && lake build
lake env lean CheckAxioms.lean > /tmp/paper12-axioms.txt
diff -u axiom-report.txt /tmp/paper12-axioms.txt
sha256sum --strict -c verification.sha256
```

With a normal elan installation on another machine, use its own bin directory on `PATH`. The default target imports every proof. It rejects a public theorem whose transitive dependencies exceed `propext`, `Classical.choice`, and `Quot.sound`. It also prints the dependencies of every named public theorem. The complete expected output is in [axiom-report.txt](axiom-report.txt). The two finite certificates use Lean kernel reduction. The toolchain and bundled Lean libraries suffice for the build.

The clean build on the aarch64 VPS took 20.425 seconds with zero warnings or errors. The axiom report now covers 115 public theorems across the exact prefix modules. Of these, 72 use `propext`, `Classical.choice` and `Quot.sound`, 37 use `propext` and `Quot.sound`, four use only `propext`, and two digit-product checks use the kernel's `Lean.ofReduceBool` native-computation axiom. An independent integer scan through decimal length 644 reproduced all 97 certificate rows. A literal decimal/binary word comparison also reproduced the criterion at each length from 1 through 16.

## Definitions and indexing

[Spec.lean](Paper12/Spec.lean) contains the entire specification. In a valid radix, division produces the most significant digits recursively, then appends the remainder. Zero has the single digit 0. Bases below two return the empty list. `IsA181929` takes the positive part of Douglas Latimer's sequence, whose OEIS entry also includes zero. `IsA341282 k` requires positive length and excludes a match at every integer in the half-open decimal interval $[10^{k-1},10^k)$. Length one has the witness 1. [A181929](https://oeis.org/A181929) · [A341282](https://oeis.org/A341282)

Both sequences use OEIS indexing from 1. The auxiliary values are `a341282 0 = 0` and `a342363 0 = 4`. The first OEIS values are 4 and 3, respectively. The length enumeration takes the least subsequent missing length. The proof establishes existence above every cutoff, strict increase, surjectivity, and uniqueness with the stated zero convention. The difference is ordinary natural subtraction of two strictly increasing entries. The count increments at $N+1$ exactly when that length is missing. Bernard Schott posed the pattern question from the differences of the first 75 lengths, tabulated by Michel Marcus. [A341282 record](https://raw.githubusercontent.com/oeis/oeisdata/main/seq/A341/A341282.seq) · [A342363 record](https://raw.githubusercontent.com/oeis/oeisdata/main/seq/A342/A342363.seq)

## Theorem map

All names below are in the `Paper12` namespace. [Paper12.lean](Paper12.lean) imports the complete formalization.

| Paper or OEIS statement | Lean theorems | Source |
|---|---|---|
| Canonical digits, reconstruction, nonzero head, digit bounds, the generic prefix cell test and unique suffix length | `digits_valid`, `digits_value`, `digits_head`, `digits_of_word`, `digits_prefix_iff`, `prefix_cell_unique`, `digits_prefix_cell_exists_unique`, `digits_ten_decimal`, `digits_ten_binary` | [Digits](Paper12/Digits.lean) |
| Remainder decomposition of a prefix cell and exact cells for floored rational outputs | `floorDiv_eq_iff`, `prefix_cell_remainder_iff`, `digits_prefix_remainder_iff`, `digits_prefix_floor_iff`, `prefix_floor_cell_unique`, `digits_prefix_floor_cell_exists_unique` | [PrefixCells](Paper12/PrefixCells.lean) |
| Zero conventions and one-digit witness | `zero_conventions`, `one_matches`, `one_not_missing` | [Initial](Paper12/Initial.lean), [Criterion](Paper12/Criterion.lean) |
| Proposition 1.2 specialized to the binary/decimal length test | `missing_criterion`, `missing_succ_iff` | [Criterion](Paper12/Criterion.lean) |
| Theorem 1.1 exact next length in each of three intervals | `first_return`, `first_return_partition` with `FirstAfter` | [Returns](Paper12/Returns.lean) |
| Unique increasing enumeration of A341282; all A342363 differences in the three-element set; distinct missing lengths are separated by at least three | `next_exists`, `enum_first`, `enum_step`, `enum_mem`, `enum_strict`, `enum_surjective`, `enum_unique`, `enum_return`, `difference_eq`, `three_gaps`, `missing_separation`, `missing_lengths_separated` | [Enumeration](Paper12/Enumeration.lean) |
| Entries 1–5, 75, 97, 98 and first 16 exactly at 97 | `initial_lengths`, `first_difference`, `difference_97`, `before_97` | [Initial](Paper12/Initial.lean) |
| Rational interval visits; 3, 16 and 19 each occur arbitrarily late | `Rotation.exists_mantissa_between`, `infinitely_three`, `infinitely_sixteen`, `infinitely_nineteen` | [Rotation](Paper12/Rotation.lean), [Infinite](Paper12/Infinite.lean) |
| A342363 has no eventual period of any positive length | `not_eventually_periodic` | [Period](Paper12/Period.lean) |
| A341282 has natural density $\log_2(10/9)$ | `count_eq_rotation`, `density_lower`, `density_upper`, `density_decimal_bounds` | [Density](Paper12/Density.lean) |

For $P=10^{k-1}$ and $Q=2^{\lfloor\log_2 P\rfloor}$ the criterion is $5P\ge9Q$. At a missing length the next gap is 3 if $625P\ge1152Q$, 16 if $5^{16}P<2^{38}Q$, and 19 in the remaining interval. The finite return certificate proves the absence of every intervening missing length. The initial-term certificate supplies 97 proposed binary exponents and successor lengths. Each row checks the exponent bounds and the proved successor rule. Its conclusion transfers to the enumeration defined in the specification.

The density proof counts how often multiplying two normalized powers crosses the next power of two. Summing the resulting changes of binary exponent in two orders gives the comparison for intervals with orbit endpoints. A pigeonhole argument supplies orbit endpoints on either side of a prescribed rational threshold. All these comparisons are over natural numbers. For every strict rational lower cut $p/q$ of $\log_2(10/9)$ the proof gives $pN<q\,\mathrm{count}(N)$ eventually, and for every strict upper cut it gives the reverse inequality. In particular $0.15200<\mathrm{count}(N)/N<0.15201$ eventually.

The nonperiodicity proof uses a different consequence of normalization. A period of the gaps would put an infinite arithmetic progression inside the missing lengths. On such a progression the binary exponent would have a fixed increment. The resulting ratio of powers would eventually leave the missing interval because a positive power of ten cannot equal a power of two.

## Fermat-prefix finite core

[FermatPrefix.lean](FermatPrefix.lean) defines the Fermat numbers, binary index blocks, and cross-multiplied integer cells for the multiplier `2^j * p / 2^q`. `fermatPrefixHit_iff_prefix` connects the cell definition to the binary prefix of the floored rational output. For normalized dyadic data `2^q ≤ p < 2^(q+1)` and `q ≤ L`, `dyadic_block_hit_iff_of_normalized` proves that every index in the level-`L` block hits exactly when it equals `p * 2^(L-q)`. The more general `dyadic_block_hit_iff_of_candidate_cells` exposes the finite candidate-cell hypotheses directly. [FermatPrefixCheck.lean](FermatPrefixCheck.lean) checks the first Fermat values, cell construction, and dyadic examples. Real algebraic cutoffs and log-star asymptotics remain in the companion note.

## Digit-product finite core

The separate [`DigitProduct` library](DigitProduct.lean) formalizes the finite combinatorial portion of the digit-product note. [`DigitProduct/Cells.lean`](DigitProduct/Cells.lean) defines both product conventions and specializes the generic prefix-cell criterion to decimal ordinary products and binary products of nonzero digits. [`DigitProduct/Ternary.lean`](DigitProduct/Ternary.lean) enumerates ternary suffix words and proves the binomial completion identities for ordinary and nonzero digit products.

[`DigitProductCheck.lean`](DigitProductCheck.lean) contains executable output and theorem checks. The native-checked search through exponent 5000 returns `[0, 1, 2, 3, 4, 15]`, with data `[(1, 0), (1, 0), (2, 2), (2, 1), (3, 3), (10, 9)]`. The theorem `known_ordinary_contribution_formula` checks the resulting contribution formula from the note. The analytic growth claims, the general base-$b$ identity, the published $2\cdot3^{45}$ completeness range, and the decimal sequence enumeration are outside this finite formalization.

[Build-time dependency check](CheckAxioms.lean) · [Source and verification hashes](verification.sha256)
