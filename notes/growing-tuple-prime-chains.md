# Growing-tuple conditional bounds for prime-prefix chains

Let \(H_b(X)\) be the longest chain in the prime prefix poset below \(X\). The unconditional result is \(H_b(X)/\log\log X\to\infty\). The fixed-gap hypothesis in [prime-prefix-chain-height.md](prime-prefix-chain-height.md) gives a conditional lower bound with coefficient \(1/A\).

A stronger growing-tuple model predicts the coefficient \(1\).

## Nested prime forms

Define
\[
 T_j(z)=b^j(z+1)-1,\qquad j\ge0.
\]
They satisfy
\[
 T_{j+1}(z)=bT_j(z)+(b-1).
\]
Whenever \(T_0(z),\ldots,T_{r-1}(z)\) are prime, they form a prime-prefix chain. For \(z\in[b^{m-1},b^m)\), \(T_j(z)\) has exactly \(m+j\) base-\(b\) digits.

The tuple is admissible. Its singular series satisfies
\[
 \mathfrak S_{b,r}\ge e^{-Cr}
\]
for an absolute \(C\). This follows by separating primes \(p\le2r\) from \(p>2r\) in the local factors.

## Growing Hardy–Littlewood hypothesis

Assume that for every fixed \(\delta\in(0,1)\), all sufficiently large \(m\), and
\[
 r\le(1-\delta)\frac{m\log b}{\log m},
\]
the count
\[
 N_{m,r}
 =
 \#\left\{
 z\in[b^{m-1},b^m):
 T_0(z),\ldots,T_{r-1}(z)\text{ are prime}
 \right\}
\]
satisfies
\[
 N_{m,r}\ge
 \frac12\mathfrak S_{b,r}
 \int_{b^{m-1}}^{b^m-1}
 \prod_{j=0}^{r-1}\frac{dt}{\log T_j(t)}.
\tag{GHL}
\]
This is a uniform conjecture for tuple length \(r\asymp m/\log m\), with coefficients as large as \(b^r\).

Taking
\[
 r=\left\lfloor(1-\delta)\frac{m\log b}{\log m}\right\rfloor
\]
and using \(\mathfrak S_{b,r}\ge e^{-Cr}\) gives
\[
 \log N_{m,r}\ge\delta m\log b-o(m).
\]
Hence \(N_{m,r}>0\) for all sufficiently large \(m\). Choosing \(m\) slightly below \(\log_bX\) keeps the terminal prime below \(X\), so
\[
 \liminf_{X\to\infty}
 \frac{H_b(X)\log\log X}{\log X}\ge1.
\tag{1}
\]

A Maynard-style sufficient hypothesis is a uniform lower bound for the number of \(z\) for which at least
\[
 r_m=(1-\delta)\frac{m\log b}{\log m}
\]
of \(K_m=o(m)\) forms \(T_j(z)\) are prime. Fixed-\(r\) Maynard estimates do not supply this growing-tuple uniformity.

## Random-prime upper hypothesis

Let \(\operatorname{pref}_{L,\ell}(n)\) be the length-\(\ell\) prefix of an \(L\)-digit base-\(b\) word. Assume that for every fixed \(A,\varepsilon>0\), uniformly for
\[
 s\le A\frac L{\log L},\qquad
 L^{1/2}\le\ell_1<\cdots<\ell_s\le L,
\]
the joint prime-prefix count satisfies
\[
 P_L(\ell_1,\ldots,\ell_s)
 \le
 e^{\varepsilon L}b^L
 \prod_{i=1}^s\frac1{\ell_i\log b}.
\tag{PPU}
\]
Put
\[
 S_L=\sum_{\ell=\lceil L^{1/2}\rceil}^L\frac1{\ell\log b}
 =\frac{\tfrac12\log L+O_b(1)}{\log b}.
\]
Summing (PPU) over \(s\)-element length sets gives
\[
 \sum_{\ell_1<\cdots<\ell_s}
 P_L(\ell_1,\ldots,\ell_s)
 \le
 e^{\varepsilon L}b^L\frac{S_L^s}{s!}.
\]
For
\[
 s=\left\lfloor(1+\delta)\frac{L\log b}{\log L}\right\rfloor,
\]
Stirling's formula makes the right side smaller than \(1\) for sufficiently small fixed \(\varepsilon\) and large \(L\). Thus
\[
 \limsup_{X\to\infty}
 \frac{H_b(X)\log\log X}{\log X}\le1.
\tag{2}
\]

Combining (1) and (2) yields the conditional prediction
\[
 \boxed{
 H_b(X)\sim\frac{\log X}{\log\log X}.
 }
\]
The lower and upper hypotheses are substantially stronger than fixed-tuple Maynard estimates and ordinary pairwise Hardy–Littlewood asymptotics.
