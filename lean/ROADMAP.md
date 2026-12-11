# Formalization roadmap

The zero-dependency Lean workspace is best suited to exact statements over
natural numbers, lists, finite certificates, and algebraic identities. The
table separates that elementary layer from the main claims whose proofs use
analysis, Diophantine approximation, analytic number theory, dynamics, or
fractal and Fourier methods.

| Paper | Elementary exact layer | Main analysis-dependent layer |
|---|---|---|
| [1 · Self-prefix seven bases](../preprints/self-prefix-seven-bases/README.md) | Digit cells, binomial identities, finite radix checks | Equidistribution, zero-entropy survivors, Subspace Theorem, Hausdorff dimension |
| [2 · Multibase shrinking targets](../preprints/multibase-shrinking-targets/README.md) | Integer radix maps, valuation partitions, finite interval intersections | Shrinking-target dimensions and exceptional slope spectra |
| [3 · Roth power sums](../preprints/roth-power-sums-recurrence/README.md) | Power-sum identities and exact rational inequalities | Roth, Subspace Theorem, algebraic approximation, recurrence dimensions |
| [4 · Fourier decay and recurrence](../preprints/fourier-decay-powers-recurrence/README.md) | Power and recurrence orbit identities, finite prefix cells | Fourier decay, energy measures, Rajchman gauges, absolute normality |
| [5 · Hyperbolic toral targets](../preprints/hyperbolic-toral-fourier-targets/README.md) | Integer matrix recurrences and lattice calculations | Hyperbolic dynamics, oscillatory integrals, curvature decay, Fourier dimension |
| [6 · Fourier prefix phase transitions](../preprints/fourier-prefix-phase-transitions/README.md) | Exact digit windows and finite monomial tests | Fourier dimension, analytic phases, mass transference, normality |
| [7 · Pisot and decimal prefixes](../preprints/pisot-coupled-and-decimal-prefixes/README.md) | Recurrence identities, numeration words, finite-state certificates | Pisot projections, entropy, logarithmic forms, Hausdorff dimension |
| [8 · Metallic Pisot and Apéry prefixes](../preprints/metallic-pisot-and-apery-prefixes/README.md) | Pell and recurrence identities, exact finite trial checks | Pisot projection theory, Diophantine approximation, finite-type estimates |
| [9 · Partitions and factorial prefixes](../preprints/partitions-quasipolynomial-factorial-prefixes/README.md) | Sequence recurrences, floors, and exact prefix cells | Partition and factorial asymptotics, discrepancy, mass transference |
| [10 · Cubic Pisot cycles](../preprints/cubic-pisot-cycles-and-joint-suffixes/README.md) | Trace identities, recurrence words, bounded finite searches | Pisot suffix bounds, linear forms, effective Diophantine estimates |
| [11 · Growing prefix functions](../preprints/growing-prefix-functions/README.md) | Floor-output definitions and cell inequalities | Partition asymptotics, polynomial approximation, Hausdorff and Fourier dimension |
| [12 · Cross-base prefix words](../preprints/cross-base-prefix-words/README.md) | Digit reconstruction, prefix cells, exact enumeration, finite return certificates | Power-output transition laws, logarithmic rotations, Hausdorff gauge and necklace spectra |
| [13 · Oscillating recurrences](../preprints/oscillating-recurrence-prefixes/README.md) | Complex recurrence algebra and finite digit tests | Equidistribution, prime-index asymptotics, Gaussian and Fourier estimates |
| [14 · Triangles and factorials](../preprints/triangles-and-factorial-prefixes/README.md) | Binomial identities, factorial recurrences, finite cell checks | Asymptotic counting, discrepancy, and analytic number theory |
| [15 · Divisor and digit-regular prefixes](../preprints/divisor-and-digit-regular-prefixes/README.md) | Divisor identities, squarefree tests, exact binary counts | Selberg–Delange, Erdős–Kac, smooth-number estimates, digit entropy |
| [16 · Doubly exponential orbits](../preprints/doubly-exponential-orbit-prefixes/README.md) | Orbit recurrences, integer digit comparisons, finite run bounds | Baire category, Hausdorff gauges, shrinking targets, Diophantine spacing |
| [17 · Prime factors and radicals](../preprints/prime-factors-and-radicals-prefixes/README.md) | Divisibility, radicals, squarefree and prefix-cell identities | Prime number theory, smooth cofactors, density and transition asymptotics |
| [18 · Iterated prefix chains](../preprints/iterated-prefix-chains/README.md) | Iterated cell inequalities, polynomial identities, finite depth certificates | Prime distribution, algebraic rigidity, and depth-(k) fractal dimensions |
| [19 · Joint prefix and suffix words](../preprints/joint-prefix-suffix-words/README.md) | Prefix/suffix interval arithmetic and polynomial identities | Irrational approximation, Hausdorff dimension, Fourier dimension and gauges |
| [20 · Prime and power prefix posets](../preprints/prime-and-power-prefix-posets/README.md) | Divisibility posets, power identities, reduced-fraction inequalities | Prime-counting asymptotics, Pell corrections, periodic fractal laws |

The current Paper 12 development covers the exact digit layer. The new
`PrefixCells` module adds the remainder and floored-rational forms that can be
reused by Papers 9, 11, 12, 14, 18, and 19. The analytic layers remain
roadmap items until the workspace has the corresponding real, measure, and
Fourier libraries.

Paper 5 now has an elementary core in [`Paper5.lean`](Paper5.lean). It stops
at integer 2 by 2 matrix algebra, power recurrences, and cat-map lattice
orbits. Hyperbolicity, toral shrinking-target dynamics, oscillatory
integrals, Fourier decay, measures, and dimensions remain outside this
zero-dependency development.
