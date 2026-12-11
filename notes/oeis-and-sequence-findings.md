# OEIS-linked and integer-sequence findings

This note records the sequence-related results from the prefix-word investigations. A prefix hit means that the leading digits of one integer reproduce all digits of another integer. OEIS entries are used as reference points. The results below remain research notes and preprints, and the OEIS entries have not yet been updated.

## Exact results

### A181929, A341282 and A342363

The positive part of A181929 consists of integers whose decimal word is a prefix of the binary word of the same integer. The first examples are

```text
1, 10, 110, 10011, ...
```

A341282 records the decimal lengths for which no such integer exists. Its natural density is

\[
\log_2(10/9).
\]

The consecutive differences in A342363 are exactly

\[
\{3,16,19\}.
\]

Each of the three gaps occurs infinitely often. The first gap of 16 is the jump from 628 to 644, which is the 97th difference. The difference sequence is not eventually periodic. The successful binary length gaps in the complementary problem are exactly \(3,4,7\), each infinitely often.

The exact criterion, enumeration, density, gap laws, infinitude statements and nonperiodicity statement are formalized in Lean. See [the cross-base preprint](../preprints/cross-base-prefix-words/README.md) and [the Lean summary](../lean/README.md).

### A003714

Binary words without adjacent ones occur as Zeckendorf words in the same order on consecutive integer intervals. For a fixed binary length, the Zeckendorf rank is an explicit Fibonacci shift of the binary rank. In the related binary-to-Zeckendorf prefix problem, the successful length gaps are eventually exactly \(2,3,5\), for every fixed positive multiplier.

See [the binary Zeckendorf note](binary-zeckendorf-prefix-words.md).

### A066771

For

\[
u_n=\operatorname{Re}((3+4i)^n),
\]

the two numbers \(|u_n|\) and \(|u_{2n}|\) never both begin with the digit 1 in base five. For every \(0<r<2\), there are infinitely many \(n\) for which both begin with at least \(\lfloor r\log_5 n\rfloor\) consecutive 4s.

See [the oscillating-recurrence preprint](../preprints/oscillating-recurrence-prefixes/README.md).

### A002378

For the reciprocal-prefix problem at multiplier 1, the exceptional bases are exactly the pronic numbers \(n(n+1)\). The exception occurs only at the first relevant scale. Higher powers of the base cannot create another exception.

See [the reciprocal half-digit note](reciprocal-half-digit-prefixes.md).

### A007097, A038606 and A067928

For indexed-prime prefix iteration, no positive integer can form a two-step self-prefix chain. For polynomial sequences of degree at least two, every sufficiently large three-edge start continues indefinitely.

See [the iterated-prefix preprint](../preprints/iterated-prefix-chains/README.md).

## Exhaustive finite confirmations

### A059795

For the decimal reversal-square prefix problem, the exact search recovers all 12 nonpalindromic terms through length 14, finds the new length-15 term \(756028308875175\), finds no length-16 term, and recovers the two length-17 b-file entries. Four later b-file entries are also checked directly. The global infinitude question remains open.

See [the midpoint note](reversal-midpoint-squares.md) and [the length-17 certificate](reversal-square-length-17.md).

### A352463

For the decimal digit-product self-prefix sequence, the first 60 hits are reproduced through 11287.

### A102483 and A346497

Direct ternary arithmetic reproduces the six known powers of two whose expansions avoid the digit 2. The direct computation reaches exponent 5000. A stronger published verification reaches \(2\cdot3^{45}\). Completeness of the known list remains a conjectural issue.

See [the digit-product note](digit-product-power-prefixes.md).

## Broader laws connected to OEIS sequences

### A006099 and A076219

For the decimal Gaussian-binomial analogue of Pascal's triangle, the only successful four-digit row indices are

```text
1111, 1122, 1123
```

Their successful column counts are respectively 2, 2 and 1118. The general commensurate-radix problem has an explicit classification and a quadratic logarithmic counting law. Related factorial-prefix questions receive power-law counting results for growing target words.

See [the triangles and factorials preprint](../preprints/triangles-and-factorial-prefixes/README.md).

### A034843 and A117771

The number of integers through \(X\) whose divisor count begins the integer has an asymptotic form

\[
cX/\sqrt{\ln X},
\]

with \(c\) between 0.2374956 and 0.2374967.

For the digit sum of \(2^k\), the five known exponents

```text
5, 9, 10, 17, 70
```

are verified through exponent 10002. They give explicit lower bounds for the associated prefix counts. Completeness of the five-exponent list remains open.

See [the divisor and digit preprint](../preprints/divisor-and-digit-regular-prefixes/README.md).

### A000215

For binary Fermat numbers, every fixed positive multiplier gives about \(\log_2 X\) prefix hits through index \(X\). The error is of iterated-logarithm size in general and bounded for algebraic multipliers. The finite-cell theorem gives an eventual exact one-hit block law for algebraic \(g=2^j c\), and for \(\sqrt2\) the cutoff is \(L=2\), with hits \(1,5,11,\ldots\) and \(\lvert N_g(X)-\log_2X\rvert\le2\) for \(X\ge4\).

See [the Fermat-orbit preprint](../preprints/doubly-exponential-orbit-prefixes/README.md) and [the finite criterion](fermat-prefix-finite-criterion.md).

### A027641 and A027642

For Bernoulli-number denominators, single prefix hits have positive natural density for every fixed multiplier. Simultaneous hits at adjacent ranks have a periodic oscillating normalized profile and generally have no natural density. The exact rational phase-cell reduction, finite von Staudt--Clausen support, divisibility by six, truncation periodicity, and the first six denominator values are formalized in Lean. The density and equidistribution arguments remain analytic.

See [the Bernoulli denominator note](bernoulli-denominator-prefixes.md).

### A007677

For the continued-fraction denominators of \(e\), the three residue-class subsequences have explicit recurrences and logarithmic asymptotics. Prefix counts for targets \(\lfloor n^r\rfloor\) have power-saving errors for \(r<10/29\), including the cube-root case. The full-index case remains open.

See [the continued-fraction note](continued-fraction-prefix-words.md).

### A007954, A051801 and A352463

For digit products and products of nonzero digits, we obtained almost-everywhere growth laws, multiplier-averaged laws and maximal-growth laws. The ordinary decimal identity sequence is A352463, whose first 60 hits are reproduced through 11287.

See [the digit-product note](digit-product-power-prefixes.md).

### A024770

For right-truncatable-prime-style prefix posets, the number of comparable prime pairs through \(X\) has order

\[
\frac{X\log\log X}{(\log b)(\log X)}.
\]

A typical prime has about \(\log\log X/\log b\) prime ancestors. Exact exhaustive certificates give \(H_2(10^9)=16\), \(H_3(10^9)=12\), and \(H_{10}(10^9)=8\). The sharp order of the longest prime-prefix chain remains open. The natural conditional prediction is \(\log X/\log\log X\).

See [the prime-prefix preprint](../preprints/prime-and-power-prefix-posets/README.md) and [the \(10^9\) certificate](prime-prefix-height-certificate.md).

## Similar sequence problems with partial progress

- For a dependent pair of radices \(B=a^\ell\) and multiplier \(g=a^s\), the successful input blocks are exactly the integers \(m\) satisfying \(m+s\equiv0\pmod\ell\) and \(m+s\le \ell m\). Every hit is \(n=d a^m\) with \(1\le d<a\), and its output prefix length is \((m+s)/\ell\). Thus the eventual block sequence is an arithmetic progression with gap \(\ell\). This is an exact sequence law, including the endpoint case \(g=1\).

- For the independent example \((a,B,g)=(2,3,5/3)\), exhaustive scanning through block 32 gives successful blocks \(0,1,7,10,15,18,26,29\). The gaps are \(1,6,3,5,3,8,3\), so five distinct gap sizes occur and a universal three-gap law above multiplier one is false. The eventual gap set for this example is still unknown.

- Reversal-square prefixes have explicit infinite families in several bases. Every base divisible by four has a nonpalindromic hit at every sufficiently large odd length, and bases congruent to three modulo four have analogous even-length families from base 7 onward. The decimal sequence A059795 is now exhaustively certified through length 17, with a new length-15 term and no length-16 term, while global infinitude remains open.

- Binary-to-decimal prefixes of \(n^4\) have only the trivial hit \(n=1\) below \(2^{1001}\). Fixed sparse binary families and every fixed run-count family have only finitely many hits. The all-integer question remains open. See [the \(n^4\) note](unscaled-n4-prefix-obstruction.md).

- Central-binomial prefix-suffix joint hits are absent through \(10^8\) in sixteen prime-power bases. Infinitude remains open. See [the central-binomial note](central-binomial-joint-hits.md).

- The sequence \(\lfloor n^{\ln n}\rfloor\) has an exact shrinking-target formulation. Certified Arb searches find 54 upper-branch hits through level 10000 and 633 through level \(10^6\), plus the trivial hit at 1. The last certified level is 992609. The conjectural asymptotic is \(\log_{10}X\). See [the multiplier-one note](log-square-multiplier-one.md).

- A universal three-gap law for fixed multipliers above one is false. The example \((a,B,g)=(2,3,5/3)\) has five observed gap sizes, including 8, in the exhaustive scan through block 32. See [the positive-multiplier scan](g-positive-cross-base-scan.md).

The OEIS references A164840, A000010, A006530, A020639, A007947, A067928, A038606, A007097, A000350, A002113, A003226, A077751, A028232 and A000110 also occur as source or comparison sequences. The repository uses them for context and related data rather than claiming a complete new classification for each one.
