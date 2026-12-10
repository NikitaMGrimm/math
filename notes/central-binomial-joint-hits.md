# Central-binomial joint prefix–suffix hits

Let
\[
 B_n=\binom{2n}{n},\qquad \ell_b(n)=\text{the base-\(b\) digit length of }n.
\]
A joint hit in base \(b\) requires
\[
 nb^k\le B_n<(n+1)b^k
\]
for some \(k\ge0\), together with
\[
 B_n\equiv n\pmod {b^{\ell_b(n)}}.
\]
The upper endpoint is strict.

## Binary suffix reduction

For \(p\mid b\), write \(e_n=v_p(B_n)\) and \(U_n=B_n/p^{e_n}\). The suffix condition is equivalent to
\[
 e_n=v_p(n)=r,\qquad
 U_n\equiv n/p^r\pmod {p^{f\ell_b(n)-r}}
\]
when \(b=p^f\).

For \(p=2\), Kummer's theorem gives
\[
 e_n=s_2(n),
\]
where \(s_2(n)\) is the binary Hamming weight. Every binary suffix therefore satisfies
\[
 s_2(n)=v_2(n).
\tag{1}
\]
The central-binomial prefix condition has the exact phase form
\[
 \left\{\log_b\frac{B_n}{n}\right\}
 \in\left[0,\log_b\left(1+\frac1n\right)\right).
\tag{2}
\]
Stirling's formula gives, on a binary prefix branch,
\[
 n=\left\lfloor c_r4^m\right\rfloor
 \quad\text{with}\quad
 c_r=\pi^{-1/3}4^{r/3},\qquad r\in\{0,1,2\},
\tag{3}
\]
up to a further shrinking fractional-part condition. Thus a binary joint hit must satisfy both the Hamming-weight valuation constraint (1) and the three-branch approximation in (3).

## An infinite family with no joint hits

For
\[
 n_s=2^{2s}-2^s,\qquad s\ge1,
\]
the suffix condition holds in every aligned power-of-two base \(2^f\) whenever the base-length congruence is satisfied. In particular these indices form the standard infinite binary suffix family.

For \(s\ge2\), Wallis bounds together with \(3<\pi<22/7\) give, with \(q=2^{2n_s-3s}\),
\[
 (n_s+1)\frac q2<B_{n_s}<n_sq.
\tag{4}
\]
The interval in (4) lies strictly between consecutive binary prefix cylinders. The required endpoint inequalities reduce to
\[
 2^{6s}<3n_s^3,\qquad
 7\cdot2^{6s+2}>22(n_s+1)^3,
\]
which hold for every \(s\ge2\). The case \(s=1\) is \(B_2=6=(2+1)2\), the excluded strict upper endpoint.

A base-\(2^f\) prefix would induce a binary prefix after expanding each radix digit into an \(f\)-bit block. Therefore
\[
 \boxed{\text{The family }n_s=2^{2s}-2^s\text{ gives no joint hit in any base }2^f.}
\]

## Exact finite exclusion

A modular recurrence for \(B_n\) was evaluated through \(n=10^8\). It agreed with exact binomial coefficients on smaller validation ranges. Every suffix index found in the prime-power bases
\[
 2,4,8,16,32,\quad
 3,9,27,81,\quad
 5,25,125,\quad
 7,49,\quad 11,\quad13
\]
failed the strict prefix inequalities. Hence the computation certifies
\[
 \boxed{\text{No joint hits occur for }n\le10^8
 \text{ in any of these bases.}}
\]
The recurrence uses only valuations and modular unit updates. The complete suffix lists are recorded in [central-binomial-suffixes](central-binomial-suffixes.md).

For binary, the finite scan includes suffix indices such as
\[
 2,12,20,56,240,992,4032,16256,65280,261632,
 884928,1047552,3274240,4192256,7604288,16773120,67100672.
\]
All fail the prefix test.

## Remaining problem

The infinite suffix families \(p^{2s}-p^s\) are arithmetically understood in prime-power bases. The power-of-two family has the obstruction above. For odd prime powers, the prefix phase still requires a shrinking approximation involving \(\log_b4\), \(\log_b n_s\), and \(\log_b\pi\). Existing standalone prefix theorems do not control the intersection with this suffix congruence.

The strongest current reduction is therefore the binary pair of conditions (1) and (3), together with the exact finite exclusion through \(10^8\). Infinitude or finiteness of all central-binomial joint hits remains open.

