# Prime-prefix chain height

Let \(H_b(X)\) be the longest chain in the prime prefix poset below \(X\). The current unconditional result is
\[
 \frac{H_b(X)}{\log\log X}\longrightarrow\infty,
 \qquad
 H_b(X)\le \lfloor\log_bX\rfloor+1.
\]
Exact records at \(X=10^8\) are
\[
 H_2=15,\qquad H_3=11,\qquad H_{10}=8.
\]
The natural random-prime scale is
\[
 H_b(X)\asymp\frac{\log X}{\log\log X}.
\]

## A conditional lower bound

Assume that for some \(A>0\) and \(C>0\), every sufficiently large \(y\) has a prime in
\[
 [y,y+C(\log y)^A].
\tag{1}
\]
Then, for every fixed base \(b\),
\[
 \boxed{
 H_b(X)\ge
 \left(\frac1A-o(1)\right)\frac{\log X}{\log\log X}.
 }
\tag{2}
\]

To prove this, let \(p\) have base-\(b\) length \(l\). Choose an integer \(K\) with
\[
 b^K>C(2\log b)^A,
\]
and put
\[
 k_l=\left\lceil A\log_b l+K\right\rceil.
\]
For sufficiently large \(l\), \(k_l\le l\), and
\[
 b^{k_l}>C\bigl(\log(b^{k_l}p)\bigr)^A.
\]
With \(B=b^{k_l}\), the interval
\[
 [Bp,B(p+1))
\]
has length \(B\) and contains a prime \(q\) by (1). The lower endpoint \(Bp\) is composite, while the strict upper bound gives \(q<B(p+1)\). Hence \(p\prec_bq\), and
\[
 \ell_b(q)=l+k_l.
\]
Iterating this bound from a fixed starting prime gives
\[
 H_b(X)\ge
 \left(\frac1A-o(1)\right)\frac{\log X}{\log\log X}.
\]
The usual Cramér scale \(A=2\) predicts the coefficient \(1/2\).

A stronger hypothesis
\[
\pi(y+h)-\pi(y)\gg_\eta \frac h{\log y}
\quad\text{for all large \(y\) and }h\ge(\log y)^{1+\eta}
\]
would give
\[
 \liminf_{X\to\infty}
 \frac{H_b(X)\log\log X}{\log X}\ge\frac1{1+\eta}.
\]
Taking this for every fixed \(\eta>0\) would yield a lower coefficient of \(1\).

The argument uses a prime in the half-open prefix interval. An endpoint prime at \(b^k(p+1)\) belongs to the next prefix cell, so choosing the interval as \([b^kp,b^k(p+1))\) preserves the strict prefix relation.

## Explicit constructions and barriers

In base two, one-digit chains are Cunningham chains
\[
 p\mapsto2p+1.
\]
Their unboundedness already contains the Sophie Germain prime problem. In base ten, one-digit chains are right-truncatable primes. The largest known chain has length eight, ending at \(73939133\).

The Maynard family
\[
 T_j(z)=b^j(z+1)-1
\]
gives arbitrarily long finite saturated chains under Dickson-type hypotheses. The fixed-\(m\) Maynard theorem used in the repository gives the unconditional \(H_b(X)/\log\log X\to\infty\) result, with no quantitative rate as \(m\) grows.

A logarithmic lower bound would require a uniform prime-chain construction with depth growing on the \(\log X/\log\log X\) scale. Fixed-length Maynard tuples do not supply that uniformity.

