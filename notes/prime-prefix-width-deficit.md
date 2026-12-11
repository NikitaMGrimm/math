# Prime-prefix width deficit

Fix a radix \(b\ge2\). Let \(W_b(X)\) be the width of the prime prefix poset below \(X\), and put
\[
 D_b(X)=\pi(X)-W_b(X).
\]
A prime \(p\) contributes to \(D_b(X)\) when some interval
\[
 I_k(p)=[b^kp,b^k(p+1))
\]
contains a larger prime below \(X\).

The existing preprint proves
\[
 \frac{X}{(\log X)^{J_b}}\ll_b D_b(X)
 \ll_b\frac{X\log\log X}{(\log b)(\log X)^2}
\]
for some fixed \(J_b\). Exact sieving through \(X=10^8\) gives
\[
\begin{array}{c|r|r|r}
b&D_b(10^8)&\text{comparable pairs}&\text{height}\\ \hline
2&924610&24455193&15\\
3&676673&14912803&11\\
10&366241&6869145&8
\end{array}
\]
and supports the scale
\[
 D_b(X)\asymp_b\frac{X\log\log X}{(\log X)^2}.
\]

## Deduplication reduction

For \(B_k=b^k\), define
\[
 N_k(X)=
 \sum_{0\le r<B_k}
 \#\{p\le (X-1-r)/B_k:
   p,\ B_kp+r\text{ are prime}\}.
\]
Let \(M_k(X)\) be the set of prime \(p\) for which \(I_k(p)\cap[1,X)\) contains a prime.

Assume the standard uniform upper-bound sieve for nondegenerate triples of affine linear forms. For \(j<k\le K\), and after removing the cases where the two descendant forms coincide, it gives
\[
 \sum_{r<B_j}\sum_{s<B_k}
 \#\{p\le X/B_k:
 p,\ B_jp+r,\ B_kp+s\text{ are all prime}\}
 \ll_b \frac{B_jX}{(\log X)^3}.
\tag{1}
\]
The average local factors over \(r,s\) are bounded. Fixed-divisor cases contribute only zero or finitely many small exceptions.
The diagonal cases \(j=k\) or \(r=s\) contain only two distinct forms and are handled separately by the two-linear-form sieve, contributing \(O_b(X/(\log X)^2)\).

Same-scale multiple children and cross-scale overlaps therefore contribute
\[
 \ll_b\frac{B_KX}{(\log X)^3}.
\]
Choose
\[
 K=\lfloor\log_b\log X\rfloor.
\]
Then \(B_K\le\log X\). Prefixes with \(k>K\) satisfy \(p<X/B_{K+1}\), so the prime number theorem contributes \(O_b(X/(\log X)^2)\). The union of marked prefixes consequently satisfies
\[
 \boxed{
 D_b(X)=\sum_{k\le\log_b\log X}N_k(X)
 +O_b\left(\frac{X}{(\log X)^2}\right).
 }
\tag{2}
\]

This separates the conjectural main term from overlaps and chain multiplicities. The remaining lower-bound problem concerns the individual two-form counts \(N_k(X)\).

## Upper bound and lower-bound obstruction

The two-linear-form sieve gives \(N_k(X)\ll_b X/(\log X)^2\) uniformly for \(k\le\log_b\log X\). Summing those scales proves the existing upper bound.

For a fixed \(k\), a matching lower bound would require many prime pairs
\[
 p,\qquad b^kp+r.
\]
When \(b=2\) and \(k=1\), one of the forms is \(p,2p+1\), the Sophie Germain condition. The parity obstruction prevents current sieve methods from supplying the needed lower bound. Maynard's fixed admissible tuples yield the existing unconditional lower bound
\[
 D_b(X)\gg_b\frac{X}{(\log X)^{J_b}}.
\]

The Maynard construction can be counted without a multiplicity loss. Choose a fixed admissible tuple
\[
 T_j(z)=b^j(z+1)-1,\qquad 1\le j\le K,
\]
and take \(z\in[x,2x]\) with \(x=\lfloor X/(3b^K)\rfloor\). If two forms \(T_i(z)\) and \(T_j(z')\) with \(i<j\) were equal, then
\[
 z+1=b^{j-i}(z'+1)\ge2(x+1)>2x+1,
\]
contradicting \(z+1\le2x+1\). Hence \((z,j)\mapsto T_j(z)\) is injective on this interval. Maynard's theorem with \(m=2\) therefore gives
\[
 D_b(X)\gg_b\frac{X}{(\log X)^K}
\]
with no additional factor \(K\). The exponent \(K\) remains the fixed tuple size.

## Conditional asymptotic

For \(B=b^k\ll\log X\), the expected number of prime descendants of a prime prefix is of order \(B/\log X\). There are \(X/(B\log X)\) prime prefixes, so the marked-prefix count at one scale is of order
\[
 \frac{X}{(\log X)^2}.
\]
There are \(\log_b\log X\) relevant scales. Uniform Hardy–Littlewood estimates for the pairs \(p,Bp+r\), together with (2), would give
\[
 \boxed{
 D_b(X)\sim
 \frac{X\log\log X}{(\log b)(\log X)^2}.
 }
\tag{3}
\]
The local singular-series average is expected to tend to one as \(k\to\infty\), while the finitely many small \(k\) affect only the lower-order term.

The exact computation at \(10^8\) is consistent with the leading normalization after finite-scale corrections. The current rigorous frontier is the deduplication formula (2) plus the Maynard lower bound, with (3) conditional on uniform prime-pair asymptotics.
