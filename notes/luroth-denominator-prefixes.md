# Simultaneous full words in two Lüroth denominators

For almost every real input, the full base-$b$ word for $n$ prefixes each of two natural Lüroth denominators about $\log_b X$ times through stage $X$. The overlap depends on the ratio of two fixed multipliers. Equal multipliers retain about $73.55\%$ of the single hits in binary and $50.92\%$ in decimal. A series in the multiplier ratio decides whether there are infinitely many joint hits. [Math repository](https://github.com/NikitaMGrimm/math)

## The two denominators and the prefix test

For $x\in(0,1)$, take its ordinary Lüroth digits $a_1,a_2,\ldots$, all at least two. For a digit $a$, the inverse branch is $F_a(y)=1/a+y/[a(a-1)]$. The branches take $(0,1)$ onto the disjoint intervals $(1/a,1/(a-1))$, which cover $(0,1)$ apart from endpoints. The endpoints of all finite digit cylinders form a countable set that we can discard. Define

$$
C_0=1,\qquad C_n=\prod_{i=1}^n a_i(a_i-1),\qquad Q_n=C_{n-1}a_n.
\tag{1}
$$

Composing the first $n$ branches gives $x=\sum_{j=1}^n 1/Q_j+y/C_n$ for the tail $y\in(0,1)$. Thus $C_n$ is the reciprocal cylinder length and $Q_n$ is the displayed term denominator. Also $Q_j\mid C_j\mid C_{n-1}\mid Q_n$ for $j<n$, so $Q_n$ is a common denominator for the partial sum. The laws below use the unreduced denominators in (1). Each cylinder has Lebesgue measure $\prod_{i=1}^n p_{a_i}$, where $p_a=1/[a(a-1)]$. This proves that the digits are independent with these common probabilities. [Jager and de Vroedt, *Lüroth series and their ergodic properties*](https://linkinghub.elsevier.com/retrieve/pii/1385725869900237), [Giuliano, denominator conventions in Section 1](https://reference-global.com/download/article/10.1515/udt-2016-0020.pdf)

Fix an integer base $b\ge2$, positive multipliers $g_Q,g_C$, and a deterministic sequence of positive integers $T_n$. For a positive integer $T$, the word of $T$ is a prefix of the word of $\lfloor v\rfloor$ exactly when

$$
Tb^r\le v<(T+1)b^r\qquad\text{for some }r\in\mathbb Z_{\ge0}.
\tag{2}
$$

The endpoints are integers, so the inequalities apply to $v$ and $\lfloor v\rfloor$ with the same result. At stage $n$ we test $T_n$ against $g_QQ_n$ and $g_CC_n$. Write $N_Q(X)$ and $N_C(X)$ for the individual counts up to $X$, and $N(X)$ for the count of stages where both tests succeed. All almost-sure statements use Lebesgue measure on the input $x$.

## A law for deterministic target words

Let $\lambda$ be the unique number in $[1,b)$ obtained by multiplying $g_Q/g_C$ by an integral power of $b$. Write $\|u\|$ for the distance to the nearest integer and $u_+=\max(u,0)$. Set

$$
\ell_n=\log_b(1+1/T_n),\qquad d_a=\left\|\log_b\frac{a-1}{\lambda}\right\|,
\qquad I(e,d)=(e-d)_++(e+d-1)_+.
\tag{3}
$$

**Theorem 1.** For the joint count take $S(X)=\sum_{n\le X}\sum_{a\ge2}p_a I(\ell_n,d_a)$. For either individual count take $S(X)=\sum_{n\le X}\ell_n$. If $S(X)$ has a finite limit, the corresponding count is almost surely finite. If $S(X)\to\infty$, then almost surely, for every $\epsilon>0$, the corresponding count is

$$
 S(X)+O_{x,b,g_Q,g_C,(T_n),\epsilon}\!\left(\sqrt{S(X)}[\ln(2+S(X))]^{3/2+\epsilon}\right).
\tag{4}
$$

The target sequence can grow arbitrarily fast or irregularly. The full-measure set of inputs is for each fixed choice of the data.

### Distribution of the cylinder product modulo one

Write $\mathrm e(u)=\exp(2\pi i u)$ and $\varphi(h)=\sum_{a\ge2} p_a\mathrm e(h\log_b(a(a-1)))$. For every integer $k\ge1$ there is $c_{b,k}>0$ such that

$$
|\varphi(h)|\le1-c_{b,k}|h|^{-1/k}\qquad(h\in\mathbb Z,\ h\ne0).
\tag{5}
$$

To prove (5), put $f(t)=h\log_b(t(t-1))$ and $A=\lceil D|h|^{1/k}\rceil$, with $D$ a sufficiently large constant depending on $b,k$. On $[A,2A+k]$ the derivative $f^{(k)}$ has constant sign and absolute value

$$
\frac{|h|(k-1)!}{\ln b}\big(t^{-k}+(t-1)^{-k}\big).
$$

For large $|h|$ this lies between a fixed $c>0$ and $1/4$. The upper bound follows by taking $D$ large, and the lower bound uses $t\le2A+k$ and $A\asymp |h|^{1/k}$. The $k$-th unit forward difference at an integer $a$ is the integral of $f^{(k)}(a+u_1+\cdots+u_k)$ over $[0,1]^k$. It has absolute value between $c$ and $1/4$ for blocks $a,\ldots,a+k$ in $[A,2A]$.

For any phase $\theta$, at least one member of each such block has $\|f(a+j)-\theta\|\ge c/2^{k+1}$. Otherwise express each $f(a+j)$ as $\theta$ plus an integer and an error of size less than $c/2^{k+1}$. The forward difference cancels $\theta$ and has error less than $c/2$ from an integer, which contradicts its absolute size in $[c,1/4]$. There are $\gg_k A$ disjoint blocks, and each selected digit has probability $\gg A^{-2}$. Projecting onto the direction of $\varphi(h)$ when it is nonzero gives $1-|\varphi(h)|\gg_{b,k}1/A$. For each of the finitely many remaining nonzero $h$, the adjacent phase difference $f(a+1)-f(a)=h\log_b((a+1)/(a-1))$ is nonzero and tends to zero. The phases therefore cannot all agree modulo one, and the triangle inequality is strict. This proves (5).

Let $\mu_t$ be the law on the circle of the sum of $t$ independent steps with values $\log_b(a(a-1))$ and probabilities $p_a$. Set $\mu_0$ to be the point mass at zero. We claim that its interval discrepancy satisfies, for every $B>0$,

$$
D_t=\sup_J\big|\mu_t(J)-|J|\big|=O_{b,B}((1+t)^{-B}),
\tag{6}
$$

where $J$ ranges over half-open arcs and $|J|$ is their length. The bound holds for every translate of the initial phase. Here is a direct Fourier estimate that also controls atoms on arc endpoints. Expand and contract $J$ at its ends by $0<\delta<1/4$, using the full or empty circle when necessary. Convolve the two resulting indicators with the uniform probability density on $[-\delta,\delta]$ modulo one. The two functions bound $\mathbf1_J$ from above and below pointwise. Indeed an interior variable in the averaging interval moves a point by less than $\delta$, and the two extremal shifts have measure zero. Their integrals differ from $|J|$ by at most $2\delta$. At nonzero integer frequency $h$, the Fourier coefficients are $O(\min(1/|h|,1/(\delta h^2)))$, by integrating an arc indicator and the averaging density separately. These series converge absolutely to the continuous convolutions. Integrating them against $\mu_t$ or its translate, whose Fourier coefficients have modulus $|\varphi(h)|^t$, gives

$$
D_t\ll \delta+\sum_{1\le h\le H}\frac{|\varphi(h)|^t}{h}+\frac1{\delta H}.
$$

For $t\ge2$ take $\delta=t^{-B}/8$, $H=\lceil t^{2B+1}\rceil$ and an integer $k>2(2B+1)$. By (5) the terms $|\varphi(h)|^t$ in the sum are at most $\exp(-c'\sqrt t)$ uniformly for $h\le H$. This proves (6) after enlarging the constant for $t=0,1$.

There is no exponential interval discrepancy bound. In fact, integration of $\mathrm e(hx)=1+\int_0^x 2\pi i h\,\mathrm e(hu)\,du$ against the difference between $\mu_t$ and uniform measure gives $|\varphi(h)|^t\le2\pi |h|D_t$ for $h\ne0$. An exponential bound would force $\sup_{h\ne0}|\varphi(h)|<1$ by taking $t$-th roots. For any finite set of the step phases, partition their coordinate cube modulo one into boxes of side $1/M$. Two of the first $M^r+1$ multiples of the phase vector fall in one box when there are $r$ coordinates. Their difference gives a nonzero integer $h$ making every chosen phase within $1/M$ of an integer. The total mass of a sufficiently large finite set is arbitrarily close to one. Taking $M$ large then gives values of $\operatorname{Re}\varphi(h)$ arbitrarily close to one. For related interval discrepancy estimates on the circle, see [Su, *Convergence of random walks on the circle generated by an irrational rotation*](https://math.hmc.edu/su/wp-content/uploads/sites/10/2019/06/Convergence-of-random-walks.pdf).

### Conditional probabilities and the almost-sure error

First allow all integer suffix exponents in (2). On the logarithmic circle the resulting test is membership in a half-open arc of length $\ell_n$. Given $a_n=a$, the common variable in the two tests is $\log_b C_{n-1}$ modulo one. The two output phases differ by $\log_b((a-1)/\lambda)$ modulo one, by $C_n/Q_n=a_n-1$. Thus the initial points of the two arcs are at circular distance $d_a$. Two arcs of length $e$ with this distance $d\le1/2$ have overlap of length $I(e,d)$. Rotate the first to $[0,e)$ and take the displacement to be $d$, which is allowed by exchanging the arcs if necessary. The overlap contributes $(e-d)_+$ before wraparound and $(e-(1-d))_+$ from the wrapped part. There are at most two components. The formulas include $e=1$, when each arc is the whole circle.

Let $Y_n$ be the indicator of either relaxed individual test or the relaxed joint test, and $s_n$ its corresponding summand in $S(X)$. Let $\mathcal F_m$ be the sigma algebra of the first $m$ digits, with $\mathcal F_0$ trivial. Conditional on $\mathcal F_m$ and $a_n$ for $m<n$, there are $n-m-1$ fresh independent factors in $C_{n-1}$. Apply (6) with $B=3$ to the corresponding arc or two-component overlap and average over $a_n$. Uniformly in the past,

$$
\mathbb E(Y_n\mid\mathcal F_m)=s_n+O_b((1+n-m)^{-3}),\qquad
\mathbb E Y_n=s_n+O_b((1+n)^{-3}).
\tag{7}
$$

The same estimates hold with the test restricted to any specified set of final digits, by summing over that set. Because $Y_m$ is $\mathcal F_m$-measurable, conditioning the covariance in (7) gives $|\operatorname{Cov}(Y_m,Y_n)|\ll_b\mathbb E Y_m(1+n-m)^{-3}$. The diagonal variances are at most the means. Summing over indices in any integer interval $J$ yields

$$
\operatorname{Var}\Big(\sum_{n\in J}Y_n\Big)\ll_b\sum_{n\in J}\mathbb E Y_n.
\tag{8}
$$

Put $U_N=\sum_{n\le N}\mathbb E Y_n=S(N)+O_b(1)$. If $U_\infty<\infty$, the first Borel–Cantelli lemma gives only finitely many relaxed hits. Suppose $U_N\to\infty$. Let $n_j$ be the first index at which $U_N\ge j$, with $n_0=0$. Each increment is at most one, so $j\le U_{n_j}<j+1$, and the consecutive groups $(n_{j-1},n_j]$ have expected counts at most two. Let $Z_j$ be the centered count in group $j$.

For the first $2^k$ groups, use the dyadic partitions of $\{1,\ldots,2^k\}$ into intervals of lengths $1,2,\ldots,2^k$. An initial segment is the disjoint union of at most one dyadic interval of each length. By Cauchy–Schwarz its squared centered count is at most $k+1$ times the sum of squared centered counts over all dyadic intervals. By (8) the expectation of the sum at each scale is $O_b(2^k)$. Hence

$$
\mathbb E\max_{0\le j\le2^k}\left|\sum_{i=1}^j Z_i\right|^2\ll_b 2^k(k+1)^2.
$$

The probability that the maximum exceeds $2^{k/2}(k+1)^{3/2+\epsilon}$ is $O_b((k+1)^{-1-2\epsilon})$ by Markov's inequality. Borel–Cantelli and $k=\lceil\log_2 j\rceil$ give the error (4) at crossings. Between two crossings the uncentered count is monotone and the mean increases by at most two, giving the same error there. Replacing $U_N$ by $S(N)$ changes the center by a bounded amount. A countable intersection for $\epsilon=1,1/2,1/3,\ldots$ gives the statement for every $\epsilon>0$ on a full-measure set for the fixed data.

To return to literal words, (1) gives $Q_n,C_n\ge2^n$. The negative suffix cells in (2) have upper endpoints at most $(T_n+1)/b\le T_n$. They cannot add hits when $T_n\le\min(g_Q,g_C)2^n$. At any other stage $\ell_n\ll_{b,g_Q,g_C}2^{-n}$, so the relaxed individual hit probabilities are $O_{b,g_Q,g_C}(2^{-n}+(1+n)^{-3})$ by (7). Their sum over these stages is finite. Almost surely, removing all negative suffix exponents changes each count by a bounded amount. This proves Theorem 1 for the literal tests.

## The full index and the multiplier ratio

Take $T_n=n$. The two individual centers telescope to $\log_b(\lfloor X\rfloor+1)$. Thus, almost surely,

$$
N_Q(X)\sim\frac{\ln X}{\ln b},\qquad N_C(X)\sim\frac{\ln X}{\ln b},
\tag{9}
$$

and both satisfy (4) with that center. Define the mass of the exactly aligned digits by

$$
w(\lambda)=\sum_{\substack{j\ge0\\\lambda b^j\in\mathbb N}}
\frac1{(\lambda b^j)(1+\lambda b^j)}.
\tag{10}
$$

The sum is empty when the base-$b$ expansion of $\lambda$ does not terminate. Since $1\le\lambda<b$, exact alignment $a-1=\lambda b^j$ necessarily has $j\ge0$. For fixed $d\in[0,1/2]$, $I(\ell_n,d)/\ell_n\to\mathbf1_{d=0}$ and the ratio is bounded by one. Averaging over $a$ and then taking the average over $n$ with weights $\ell_n$ gives $S(X)/\log_b(\lfloor X\rfloor+1)\to w(\lambda)$. Theorem 1 implies $N(X)/\log_b(\lfloor X\rfloor+1)\to w(\lambda)$ in both the convergent and divergent count regimes. For $w(\lambda)>0$, this is the asymptotic $N(X)\sim w(\lambda)\ln X/\ln b$, and $N(X)/N_Q(X)$ and $N(X)/N_C(X)$ both tend to $w(\lambda)$. For $w(\lambda)=0$ the joint count is $o(\ln X)$.

**Theorem 2.** For each fixed multiplier ratio, infinitely many joint hits occur almost surely exactly when

$$
\sum_{j\ge0} b^{-2j}\ln^+\frac1{\|\lambda b^j\|}=\infty,
\tag{11}
$$

where $\ln^+ y=\max(0,\ln y)$ and a zero distance gives $+\infty$. If some $\lambda b^j$ is an integer, almost surely all but finitely many joint hits satisfy $a_n-1=\lambda b^j$ for some integer $j\ge0$. In this case (4) for the joint count also holds with center $w(\lambda)\log_b(\lfloor X\rfloor+1)$.

**Proof.** For $0<d\le1/2$, the positive terms of $(\ell_n-d)_+$ occur at $n<(b^d-1)^{-1}$. If $M$ is the number of such terms, their sum is $\log_b(M+1)-Md$. Here $M+1\asymp_b 1/d$ and $Md=O_b(1)$. The second term of $I(\ell_n,d)$ can be positive only when $\ell_n>1/2$, which holds for boundedly many $n$. Thus

$$
\sum_{n\ge1} I(\ell_n,d)=(\ln b)^{-1}\ln^+(1/d)+O_b(1),
$$

uniformly for $0<d\le1/2$. At $d=0$ the sum diverges. Tonelli's theorem now reduces divergence of $S(X)$ to divergence of $\sum_{a\ge2}p_a\ln^+(1/d_a)$.

Write $m=a-1$. Choose a nearest integer $j$ to $\log_b(m/\lambda)$ and set $v_j=\lambda b^j$. Then $m/v_j\in[b^{-1/2},b^{1/2}]$, so

$$
d_{m+1}=|\log_b(m/v_j)|\asymp_b |m-v_j|/v_j.
$$

Negative $j$ account for finitely many $m$ and cannot give equality. For each $j\ge0$, choose one nearest integer $m_j$ to $v_j$. Any other integer assigned to that level is at distance at least $1/2$ from $v_j$. Its logarithm is $O_b(\ln(2m))$, and the total contribution of all such integers is finite because $p_{m+1}=1/[m(m+1)]$. For all sufficiently large $j$, the integer $m_j$ itself is assigned to level $j$, since $|m_j-v_j|\le1/2$ and $v_j\to\infty$. Its weight is $\asymp_b b^{-2j}$. When the distance is positive, its logarithm is $\ln^+(1/\|v_j\|)+O_b(1+j)$. The sum of the errors at these weights is finite. An exact equality contributes infinity to both series and persists at all later levels. This proves (11).

If an exact equality occurs, all sufficiently large $v_j$ are integers. After the exact digits are removed, the preceding distance bound and the finitely many early levels show that the remaining logarithmic sum is finite. For the relaxed test restricted to these other digits, (7) and Tonelli therefore give a finite sum of hit probabilities. Borel–Cantelli gives the assertion about final digits, and the exact digits contribute precisely $w(\lambda)\ell_n$ to the prescribed mean at each $n$. Hence $S(X)=w(\lambda)\log_b(\lfloor X\rfloor+1)+O(1)$, proving the improved center. $\square$

### Exceptional ratios

The nonterminating ratios satisfying (11) form a dense $G_\delta$ in $[1,b)$ of Hausdorff dimension zero. Every member is transcendental.

To see density, the summands of (11) are nonnegative lower semicontinuous functions with the value $+\infty$ at zero distances. The sum is the supremum of its partial sums and is lower semicontinuous. Its divergence set is the intersection of the open sets on which the sum exceeds each positive integer. These sets are dense because they contain all numbers $m/b^j$ in $[1,b)$. The complement of each point of this countable set is also open and dense in $[1,b)$. The interval $[1,b)$ is open relative to the complete interval $[1,b]$, so the Baire theorem gives the claimed density after the terminating ratios are removed.

If (11) diverges, then $\|\lambda b^j\|<\exp(-b^j)$ for infinitely many $j$. Otherwise the tail is bounded by $\sum b^{-j}$. At level $j$ the inequality is covered by $O_b(b^j)$ intervals of diameter $2b^{-j}\exp(-b^j)$, centered at the corresponding $m/b^j$. For every $s>0$ the sum of the $s$-powers of these diameters over all levels is finite. Taking tails of the cover proves Hausdorff dimension zero.

Finally, let $\lambda$ be algebraic of degree $D$ and assume it is unequal to all $m/b^j$. Take an integer minimal polynomial $P$, and choose $m$ nearest to $\lambda b^j$. For all sufficiently large $j$, $P(m/b^j)$ is nonzero and has absolute value at least $b^{-jD}$ by clearing denominators. The mean value theorem on a fixed interval about $\lambda$ gives

$$
\|\lambda b^j\|=b^j|\lambda-m/b^j|\gg_\lambda b^{-j(D-1)}.
$$

This gives convergence of (11), including degree one. Thus each fixed nonterminating algebraic ratio gives only finitely many joint hits for almost every input. The algebraic ratios with terminating expansions obey the exact alignment law (10).

## Retention enclosures and finite checks

For equal multipliers $\lambda=1$. Write $A_b=\sum_{j=0}^{19}[b^j(1+b^j)]^{-1}$. The geometric tail gives

$$
0<w(1)-A_b<\frac{b^{-40}}{1-b^{-2}}=\frac1{b^{38}(b^2-1)}.
\tag{12}
$$

| Base $b$ | Lower bound for $w(1)$ | Upper bound for $w(1)$ |
| --- | ---: | ---: |
| $2$ | $0.735500219$ | $0.735500220$ |
| $10$ | $0.509190928$ | $0.509190929$ |

The strict decimal inequalities follow from these rational comparisons, which can be evaluated without rounding.

```python
from fractions import Fraction

for b, k in ((2, 735500219), (10, 509190928)):
    partial = sum(Fraction(1, b**j * (1 + b**j)) for j in range(20))
    upper = partial + Fraction(1, b**38 * (b*b - 1))
    assert Fraction(k, 10**9) < partial < upper < Fraction(k + 1, 10**9)
```

- Checked all 1,296 length-four cylinders on digits 2 through 7 by rational branch inversion and exact denominator divisibility.
- Checked 4,714 half-open arc intersections on grids of sizes 5, 16, 19, and 63. Independently compared 12,288 literal prefix tests with their phase tests on length-four digit cylinders on digits 2 through 5, in bases 2, 3, and 10, with multipliers $1$ and $5/3$.
- Checked 58 harmonic cutoffs and five multiplier sums by rational arithmetic. Also compared 54 numerical forward differences, evaluated at 64-digit precision, with the integral derivative bounds used in (5).
