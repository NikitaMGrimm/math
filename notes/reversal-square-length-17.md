# An exact extension of OEIS A059795 through length 17

Let \(R_L(n)\) be reversal after padding an \(L\)-digit decimal word to
width \(L\). The search requires the last digit of \(n\) to be nonzero, so
the reversal has the same width as \(n\). It includes the OEIS seed \(1\).
Every other hit in the reported range is nonpalindromic, matching the
nontrivial convention in `reversal-midpoint-squares.md`.

The exhaustive search finds one new value at length 15,

\[
             n=756028308875175.
\]

There are no hits at length 16. The exact witness is

\[
\begin{aligned}
n^2&=571578803820657013673731280625,\\
R_{15}(n)&=571578803820657.
\end{aligned}
\]

Thus the first 15 decimal digits of \(n^2\) are \(R_{15}(n)\), and the
reversal is distinct from \(n\). This value lies between the current
length-12 and length-17 entries in the OEIS record.

## Exhaustive integer test

Put

\[
 r=\lfloor L/2\rfloor,\qquad s=\lceil L/2\rceil,
 \qquad B=10^r,\qquad C=10^s.
\]

Write every \(L\)-digit candidate uniquely as

\[
 n=aB+c,
 \qquad 10^{s-1}\le a<10^s,
 \qquad 0\le c<B.
\]

Set \(u=R_r(c)\) and \(v=R_s(a)\). The padded reversal is

\[
                         R_L(n)=uC+v. \tag{1}
\]

An \(L\)-digit square has either \(2L-1\) or \(2L\) digits. On either
regime let \(D\) be \(10^{L-1}\) or \(10^L\), respectively. The prefix
condition is the exact integer equality

\[
                         \left\lfloor\frac{n^2}{D}\right\rfloor=uC+v. \tag{2}
\]

For fixed \(a\) and fixed \(D\), the left side of (2) is increasing in
\(n\). If the current part of the block is \(x\le n\le y\), every hit has

\[
 \left\lfloor\frac{x^2}{DC}\right\rfloor
 \le u\le
 \left\lfloor\frac{y^2}{DC}\right\rfloor. \tag{3}
\]

For every integer \(u\) in (3), the fixed-width reversal is an involution,
so \(c=R_r(u)\) is the only possible low block. The program constructs that
single candidate and checks (2) and the nonzero terminal digit. Therefore
every hit occurs among the tested candidates.

The program splits each high block at

\[
q_L=\left\lceil\sqrt{10^{2L-1}}\right\rceil,
\]

which makes \(D\) constant on each part. All bounds and tests use integer
arithmetic. For \(L\le18\), every intermediate square is below \(10^{36}\),
which fits in the program's unsigned 128-bit type.

## Reproduction

From the repository root, run

```sh
c++ -O3 -std=c++20 -Wall -Wextra tools/reversal_square_search.cpp \
  -o /tmp/reversal_square_search
/tmp/reversal_square_search --min-length 1 --max-length 17
```

The output is

```text
L=1 blocks=9 candidates=9 hits=1 1
L=2 blocks=9 candidates=23 hits=1 27
L=3 blocks=90 candidates=105 hits=0
L=4 blocks=90 candidates=259 hits=2 5723 6524
L=5 blocks=900 candidates=1069 hits=0
L=6 blocks=900 candidates=2668 hits=1 409761
L=7 blocks=9000 candidates=10768 hits=1 2733747
L=8 blocks=9000 candidates=26906 hits=2 38794051 80524846
L=9 blocks=90000 candidates=107905 hits=0
L=10 blocks=90000 candidates=269711 hits=4 2797727287 2926594658 4168247371 8563062337
L=11 blocks=900000 candidates=1079708 hits=0
L=12 blocks=900000 candidates=2699096 hits=1 610679929273
L=13 blocks=9000000 candidates=10799097 hits=0
L=14 blocks=9000000 candidates=26997150 hits=0
L=15 blocks=90000000 candidates=107997147 hits=1 756028308875175
L=16 blocks=90000000 candidates=269990996 hits=0
L=17 blocks=900000000 candidates=1079990996 hits=2 22020444169998484 99179549703856389
```

The lines through L=14 reproduce the 13 listed OEIS values whose decimal
length is at most 14, including the seed 1 and the 12 nonpalindromic entries
reported in the midpoint note. The length-15 line is a new exact finite
extension. The two length-17 values agree with the current final two terms of
the OEIS record. The scan does not classify later lengths, and it makes no
claim about global infinitude or finiteness of A059795.

## Lean certificate

The length-16 exclusion is formalized in
[`lean/A059795Exhaustive.lean`](../lean/A059795Exhaustive.lean). The module
proves the fixed-width reversal decomposition, its involution law, the two
square-quotient formulas, and the interval candidate reduction used by the
scan. Sixteen independent `native_decide` chunk certificates cover the full
high-block range, and `scan16_no_candidate` joins them in Lean. The theorem
`exhaustive_length16` connects that Boolean scan to the stated hit predicate.
Build the certificate from `lean/` with

```sh
../scripts/lake-build A059795Certificate
```

An independent audit reproduced the length-15, length-16, and length-17
outputs, checked the crossover split for lengths 1 through 18, and verified
the reversal inversion identity exhaustively through length 6 with randomized
checks through length 17. The audit also confirmed the exact squares and
nonzero terminal digits of all three nontrivial hits.

The current OEIS record is [A059795](https://oeis.org/A059795).
