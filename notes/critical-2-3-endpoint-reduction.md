# Critical \((2,3)\) shrinking-target endpoint

The multibase shrinking-target work leaves the homogeneous endpoint in bases \(2,3\), direction \((1,\sqrt2)\), at exponent \(\rho=4/3\), unresolved. Write
\[
 N=2^u,\qquad M=3^{\lfloor u\log_3 2\rfloor},\qquad Q=N.
\]
Then \(Q/3<M\le Q\) and \(\gcd(N,M)=1\).

## Exact four-axis reduction

A level-\(u\) hit has integers \(p,p',q,q'\) satisfying
\[
\left|c-\frac pN\right|<R_{N,1},\qquad
\left|\sqrt2c-\frac {p'}N\right|<R_{N,2},
\]
\[
\left|c-\frac qM\right|<R_{M,1},\qquad
\left|\sqrt2c-\frac {q'}M\right|<R_{M,2}.
\]
Define
\[
 z_1=\frac pN,\quad z_2=\frac {p'}{\sqrt2N},\quad
 z_3=\frac qM,\quad z_4=\frac {q'}{\sqrt2M},
\]
and
\[
 w_1=R_{N,1},\quad w_2=\frac{R_{N,2}}{\sqrt2},\quad
 w_3=R_{M,1},\quad w_4=\frac{R_{M,2}}{\sqrt2}.
\]
The associated component has length
\[
 \left[\min_i(z_i+w_i)-\max_i(z_i-w_i)\right]_+.
\]
Its nonemptiness is equivalent to the six pairwise inequalities
\[
|\sqrt2p-p'|<N(\sqrt2R_{N,1}+R_{N,2}),
\]
\[
|\sqrt2q-q'|<M(\sqrt2R_{M,1}+R_{M,2}),
\]
\[
|Mp-Nq|<NM(R_{N,1}+R_{M,1}),
\]
\[
|Mp'-Nq'|<NM(R_{N,2}+R_{M,2}),
\]
\[
|\sqrt2Mp-Nq'|
<
NM(\sqrt2R_{N,1}+R_{M,2}),
\]
\[
|Mp'-\sqrt2Nq|
<
NM(R_{N,2}+\sqrt2R_{M,1}).
\]
The first two tolerances are \(O(Q^{-1/3})\). The other four are \(O(Q^{2/3})\).

Put
\[
 h=Mp-Nq.
\]
For \(c\) in an interval of length less than one,
\[
 |h|\ll Q^{2/3},\qquad
 p\equiv M^{-1}h\pmod N,\qquad
 q=\frac{Mp-h}{N}.
\]
There is at most one admissible \(p\) in the interval for each \(h\). The same-base conditions reduce to
\[
 \|\sqrt2p\|\ll Q^{-1/3},\qquad
 \|\sqrt2q\|\ll Q^{-1/3},
\]
with the mixed inequalities supplying the remaining compatibility conditions. This is an exact reduction to \(O(Q^{2/3})\) arithmetic candidates.

## Sharp threshold and a restricted endpoint theorem

For the full homogeneous system, the existing dimension law gives
\[
 \dim_{\mathrm H}(E_\rho(0)\cap J)=\frac4\rho-3
 \quad(1<\rho<4/3),
\]
\[
 \dim_{\mathrm H}(E_{4/3}(0)\cap J)=0,
\]
and emptiness for \(\rho>4/3\). The endpoint occupancy question remains separate.

Remove the \(M\)-tests and retain only
\[
 \left|c-\frac pN\right|<R_{N,1},\qquad
 \left|\sqrt2c-\frac {p'}N\right|<R_{N,2}.
\]
At the critical widths \(R_{N,j}\asymp N^{-4/3}\), the two-coordinate overlap condition is
\[
 \|\sqrt2p\|<\Delta_N,\qquad
 \Delta_N=N(\sqrt2R_{N,1}+R_{N,2})\asymp N^{-1/3}.
\]
The continued fraction of \(\sqrt2\) has bounded coefficients. Uniformly for every block of \(L\) consecutive integers,
\[
 \#\{p\in[P,P+L):\|\sqrt2p\|<\Delta_N\}
 =
 2\Delta_NL+O(\log N).
\]
For \(p/N\) in any compact subinterval of an open interval \(J\), \(L\asymp_JN\), so every sufficiently large level has a component in \(J\). The level sets are open, and the tail unions are open and dense. Therefore the one-base restricted limsup is a dense \(G_\delta\) subset of \((0,\infty)\).

The same argument applies to strict right-sided windows. Their admissibility condition is
\[
 -NR_{N,2}<p'-\sqrt2p<\sqrt2NR_{N,1},
\]
which selects an arc of the same order. The \(M\)-only slice is handled symmetrically.

## Metric and algebraic consequences for the full endpoint

The full four-test level set is contained in the one-base \(N\)-level set. On a bounded interval it has \(O(Q^{2/3})\) components, each of length \(O(Q^{-4/3})\). Hence
\[
 \lambda(E_u(0)\cap K)\ll_K Q^{-2/3}.
\]
Since \(Q=2^u\),
\[
 \sum_u Q^{-2/3}<\infty.
\]
Borel–Cantelli gives
\[
 \lambda\!\left(\limsup_u E_u(0)\right)=0.
\]
The same conclusion holds for strict one-sided conventions.

Every positive parameter in the full endpoint limsup is transcendental. At every hit, the base-\(2\) tests give
\[
 \left|c-\frac p{2^u}\right|\ll 2^{-4u/3},
 \qquad
 \left|\sqrt2c-\frac {p'}{2^u}\right|\ll 2^{-4u/3}.
\]
At least one of \(c,\sqrt2c\) is algebraic irrational for a nonzero algebraic \(c\). Ridout's theorem for denominators supported on \(2\) excludes infinitely many approximations at exponent \(1+1/3\).

## The remaining synchronized problem

At \(\rho=4/3\), each one-base family has about \(Q^{2/3}\) components. Two independently distributed families therefore have expected cross-compatible mass
\[
 Q^{2/3}\cdot Q^{2/3}\cdot Q^{-4/3}\asymp1.
\]
The unresolved statement is a local recurrence theorem for
\[
 |h|\ll Q^{2/3},\qquad
 p\equiv M^{-1}h\pmod N,\qquad
 q=\frac{Mp-h}{N},
\]
together with
\[
 \|\sqrt2p\|\ll Q^{-1/3},\qquad
 \|\sqrt2q\|\ll Q^{-1/3}
\]
and the mixed inequalities. Ordinary bounded-type discrepancy controls consecutive \(p\)-blocks, but the relevant \(p\)-values are modular inverses of \(h\).

A concrete next theorem would assert that every open interval contains a full four-axis component at infinitely many levels. The reduction above isolates the arithmetic obstruction while proving dense \(G_\delta\) occupancy for both one-base slices and measure zero for the synchronized endpoint.

