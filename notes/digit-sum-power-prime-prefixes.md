# When an integer’s digit sum prefixes a power or the prime of the same rank

Fix an integer base $b\ge2$, and let $s_b(n)$ be the sum of the base-$b$ digits of $n$. Take $U_n=n^d$ for a fixed real $d>0$, or $U_n=p_n$ for the $n$-th prime. For every fixed multiplier $g>0$, the number of positive indices $n<X$ for which the whole word for $s_b(n)$ begins the base-$b$ word for $\lfloor gU_n\rfloor$ has order $X/\ln X$. Its leading coefficient depends on the cutoff, with a Gaussian transition when the cutoff crosses a cell for a typical digit sum. [Math repository](https://github.com/NikitaMGrimm/math)

For $a=s_b(n)>0$, the prefix condition is equivalent to the existence of a nonnegative integer suffix length $k$ with
$$
                    a b^k\le gU_n<(a+1)b^k.
\tag{1}
$$
The endpoints are integral, so flooring preserves the test. For a fixed $a$ the cells for different suffix lengths are disjoint because $a+1\le ba$. The half-open convention also applies when $a+1$ has an extra digit.

## Uniform count and the Gaussian transition

Let $N(X;g)$ count (1) at the positive integers $n<X$. Take an integer $L$ with $b^{L-1}\le X\le b^L$. The mean and standard deviation of the digit sum of a uniformly chosen padded word of length $L$ are $M$ and $W$, where
$$
 \mu=(b-1)/2,\qquad \sigma^2=(b^2-1)/12,\qquad
 M=\mu L,\qquad W=\sigma\sqrt L .
$$
Write $\Phi$ for the standard normal distribution function. For a power output put $F(x)=x^d$. For the prime output put $F(x)=\operatorname{li}^{-1}(x)$ with $\operatorname{li}(t)=\int_2^t du/\ln u$, and use $d=1$ in the formulas. Define
$$
 B=b^{1/d},\qquad
 z=\log_b\frac{gF(X)}{M},\qquad K=\lfloor z\rfloor,\qquad r=z-K,
 \qquad u_i=\frac{M}{W}\big(b^{r-i}-1\big)\quad(i=0,1).
$$

**Theorem.** For either output, as $L\to\infty$,
$$
 N(X;g)=\frac{XB^{-r}}{dM}
 \left(\sum_{0\le k<K}B^{k-K}
       +\mathbf 1_{K\ge0}\Phi(u_0)+B\mathbf 1_{K+1\ge0}\Phi(u_1)\right)
 +O_{b,d}\!\left(\frac{X\ln L}{L^{3/2}}\right).
\tag{2}
$$
The sum is empty if $K\le0$. The error is uniform in $X$ and every $g>0$, including a multiplier that varies with $X$. In the prime case one may use $X\ln X$ in place of $F(X)$ in the phase, with the same error.

### Fixed multipliers and complete blocks

For fixed $g>0$, one has $K\to\infty$ and the missing geometric weights contribute $O(XB^{-z}/L)$, which is bounded by a power of $L$. Thus one may replace the sum by $1/(B-1)$ and drop both indicators for all sufficiently large $L$ depending on $g$, with the error in (2).

The Gaussian probabilities in (2) tend to $1$ and $0$, respectively, when both $r\sqrt L$ and $(1-r)\sqrt L$ tend to infinity. In particular, when $r\to r_0\in(0,1)$, the normalized count $dM N(X;g)/X$ tends to $B^{1-r_0}/(B-1)$. When $z-h=t/\sqrt L+o(L^{-1/2})$ for integers $h$ and fixed real $t$, the normalized limit is
$$
                     \frac{1}{B-1}+\Phi\!\left(\frac{\mu\ln b}{\sigma}\,t\right).
\tag{3}
$$
For $t>0$, one has $K=h$ eventually, and $(M/W)(b^{z-h}-1)\to(\mu\ln b/\sigma)t$ gives the $i=0$ transition. For $t<0$ one has $K+1=h$ eventually, the $i=0$ term tends to $1$, and $B^{-r}B\to1$ on the $i=1$ term with the same standardized argument. The geometric contribution and the saturated $i=0$ term then add to $1/(B-1)$. For $t=0$ both sides give the same limit.

For each fixed multiplier the accumulation set of $dM N(X;g)/X$ is exactly $[1/(B-1),B/(B-1)]$. Along integer cutoffs, $z$ tends to infinity and its successive increments are $o(1)$ in absolute value. Indeed $\ln F(X+1)-\ln F(X)=O(1/X)$ and a change from $L$ to $L+1$ changes $\ln M$ by $O(1/L)$. The first upcrossing of each successive integer plus any fixed $r_0\in(0,1)$ therefore gives fractional parts tending to $r_0$. For a phase approaching an integer, (2) puts every further limit between the same endpoints, since the transitioning Gaussian term has its limiting values in $[0,1]$. The endpoints are limits of accumulation values from interior phases. In particular there are infinitely many hits for every $g>0$, with $N(X;g)\asymp_{b,d,g} X/\ln X$.

Subtracting (2) at any two cutoffs in $[b^{L-1},b^L]$ with the same $L$ gives the count in a partial block, including an endpoint inside the transition. For $U_n=n^d$ with integer $d\ge1$, the phases at $b^{L-1}$ and $b^L$ differ by $d$, so their fractional parts agree. For fixed $g$ the count in $[b^{L-1},b^L)$ is
$$
 \frac{b^L-b^{L-1}}{dM}\,
 B^{-r_L}\left(\frac{1}{B-1}
       +\Phi\!\left(\frac{M}{W}(b^{r_L}-1)\right)
       +B\Phi\!\left(\frac{M}{W}(b^{r_L-1}-1)\right)\right)
 +O_{b,d}\!\left(\frac{b^L\ln L}{L^{3/2}}\right),\qquad
 r_L=\{\log_b(g/M)\}.
\tag{4}
$$
For prime outputs the two phases approach $r_g=\{\log_b(g\ln b/\mu)\}$ modulo one with error $O(\ln L/L)$. Indeed the phase at $X=b^m$ for $m=L-1,L$ equals $m+\log_b(g\ln b/\mu)+O(\ln L/L)$ by the allowed phase substitution. The complete-block count normalized by $M/(b^L-b^{L-1})$ tends to $b^{1-r_g}/(b-1)$ if $r_g\ne0$, and to $1/(b-1)+1/2$ if $r_g=0$. In the latter case the phase error is smaller than the transition scale in (3). In either case the same normalized limit at both cutoffs gives the stated block limit on subtraction.

## Proof of the uniform formula

### A local digit-sum estimate on rank intervals

For an integer $j\ge1$ let $S_j$ be the sum of $j$ independent uniform digits in $\{0,\ldots,b-1\}$. For real $a$ put
$$
 G_j(a)=\frac{1}{\sigma\sqrt{2\pi j}}\exp\!\left(-\frac{(a-\mu j)^2}{2\sigma^2j}\right).
$$
Fourier inversion gives $\Pr(S_j=a)=G_j(a)+O_b(j^{-3/2})$, uniformly for integer $a$. The characteristic function $\psi(t)$ of one centered digit is real and even, with $\ln\psi(t)=-\sigma^2t^2/2+O_b(t^4)$ near zero. On a fixed small neighborhood the error from replacing $\psi(t)^j$ by the Gaussian characteristic function is $O_b(jt^4e^{-c_bjt^2})$, whose integral is $O_b(j^{-3/2})$. The digit support contains consecutive integers, so the modulus of $\psi$ is strictly below $1$ away from zero in $[-\pi,\pi]$. The rest of the inversion integral and the Gaussian tail give exponentially small errors.

The corresponding one-digit Taylor expansion for real exponentials gives $\mathbb E e^{t(S_L-\mu L)}\le e^{C_bLt^2}$ for small real $t$. Applying the exponential Markov inequality to both signs, with $|t|$ proportional to $\sqrt{\ln L/L}$, gives
$$
 \Pr\big(|S_L-M|>A\sqrt{L\ln L}\big)=O_b(L^{-5})
\tag{5}
$$
for a sufficiently large fixed $A=A_b$.

Represent every $0\le n<b^L$ by $L$ digits allowing initial zeros. This leaves its digit sum unchanged. Let $J\subset[0,b^L)$ be any half-open real interval, and set $\ell=L-\lceil4\log_b L\rceil$. Tile its interior by complete radix blocks of length $b^\ell$ with endpoints divisible by $b^\ell$. In each such block the high $L-\ell=O_b(\ln L)$ digits are fixed, and the low $\ell$ digits range freely. The high-digit contribution shifts the mean from $\mu\ell$ to $M+O_b(\ln L)$, while $\ell=L-O_b(\ln L)$. The derivatives of the Gaussian density with respect to its center and to the number of digits give
$$
\begin{split}
\#\{n\in J\cap\mathbb Z:s_b(n)=a\}
  ={}& |J|G_L(a)\\
     &+O_b\!\left(|J|\left(L^{-3/2}
       +\frac{\ln L}{L}e^{-c_b(a-M)^2/L}\right)+b^\ell\right)
\end{split}
\tag{6}
$$
uniformly in $J,a$. To see the localized factor, along the interpolation of means and variances the derivative in the mean is at most $O_b(L^{-1}e^{-c_b(a-M)^2/L})$ and that in the digit count at most $O_b(L^{-3/2}e^{-c_b(a-M)^2/L})$. A polynomial factor in $|a-M|/\sqrt L$ from differentiation is absorbed in a slightly smaller Gaussian exponent, since the mean displacement is $O_b(\ln L)$. The local Fourier estimate applies to each complete block. The two partial radix blocks cost $O(b^\ell)$, for both the integer count and the length term.

### Passing from cells to cutoff probabilities

Set $X_0=X/L^3$. The indices below $X_0$ cost $O(X/L^3)$. By (5) and the $L$-digit padding, restricting to integer targets $a$ in the central range $|a-M|\le A\sqrt{L\ln L}$ costs another $O_b(b^L L^{-5})$. On $[X_0/C,CX]$ for every fixed $C>1$ one has $\ln x\asymp_b L$ for large $L$.

In the prime case we compare $p_n$ with $F(n)$ using the prime number theorem with arbitrary fixed logarithmic saving. Since $\pi(p_n)=n$ and $p_n\asymp n\ln n$, that estimate gives $\operatorname{li}(p_n)=n+O_D(n L^{-D})$ for every fixed $D>0$ after increasing the logarithmic saving. The derivative $\operatorname{li}'(t)=1/\ln t$ and the bound $F(n)\asymp n\ln n$ convert this to $p_n/F(n)=1+O_D(L^{-D})$ on the rank range. [Johnston and Yang, Corollary 1.3](https://arxiv.org/html/2204.01980v2)

For both comparison functions the logarithmic derivative satisfies
$$
\lambda(x):=\frac{xF'(x)}{F(x)}= d+O_{b,d}(L^{-1})
\tag{7}
$$
on the rank range. This is exact for powers. For primes it follows from $F'(x)=\ln F(x)$ and $\operatorname{li}(t)=t/\ln t+O(t/(\ln t)^2)$.

For $k\ge0$, define the center $\xi_k$ by $gF(\xi_k)=M b^k$ when it exists on the increasing branch of $F$. For a relevant scale the rank interval for $F(n)$ at target $a$ is
$$
 I_{a,k}=[F^{-1}(a b^k/g),F^{-1}((a+1)b^k/g)).
$$
For central $a$, if a cell or its prime counterpart meets $[X_0,X)$ at $n$, then $F(n)/F(\xi_k)$ is bounded above and below by positive constants. The lower bound on $\lambda$ in (7) puts all such centers in $[X_0/C,CX]$ for a sufficiently large fixed $C$. The upper bound on $\lambda$ separates consecutive centers by ratios bounded away from $1$. Hence there are $O_{b,d}(\ln L)$ values of $k$ in this range and $\sum_k \xi_k\ll_{b,d} X$.

In the prime substitution an altered membership can occur only $O_D(\xi_k L^{-D})$ from an endpoint of $I_{a,k}$, by the relative approximation for $p_n$ and the lower bound on $\lambda$ in (7). The number of altered ranks is at most
$$
 O_{b,D}\!\left(\sqrt{L\ln L}\left(X L^{-D}+\ln L\right)\right)
$$
by counting integers in the closed endpoint neighborhoods for all $O_b(\sqrt{L\ln L})$ central targets and all relevant suffixes. For $D\ge4$ this is below the error in (2). For powers the intervals $I_{a,k}$ already give the exact rank test.

For each relevant $k$, the cell has length at most $O_{b,d}(\xi_k/L)$. Its unrestricted length is
$$
 |I_{a,k}|=\frac{\xi_k}{dM}
               +O_{b,d}\!\left(\frac{\xi_k(|a-M|+1)}{L^2}\right),
\tag{8}
$$
uniformly for central $a$. For a real parameter $v\in[a,a+1]$, the derivative of $x=F^{-1}(v b^k/g)$ with respect to $v$ is $x/(v\lambda(x))$. Equation (7) gives $|x/\xi_k-1|\ll_{b,d}(|a-M|+1)/L$. Integrating the derivative over that unit interval gives (8).

Apply (6) to $I_{a,k}\cap[X_0,X)$ and sum over the central targets and relevant suffixes. Each length is $O_{b,d}(\xi_k/L)$, and $\sum_a e^{-c_b(a-M)^2/L}\ll_b\sqrt L$. With $O_b(\sqrt{L\ln L})$ targets and $\sum_k\xi_k\ll_{b,d} X$, the length-proportional errors in (6) total $O_{b,d}(X\ln L/L^{3/2})$. The radix-block edge errors total $O_{b,d}(b^\ell\sqrt{L\ln L}\ln L)$, which is smaller since $b^\ell\ll_b X L^{-4}$.

The cells for a fixed $k$ occur in order of $a$. At most two cells are cut by the rank endpoints, each costing $O_{b,d}(\xi_k/L^{3/2})$ in Gaussian-weighted length. With $t_x=gF(x)/b^k$, the sum can be taken over $t_{X_0}\le a<t_X$ at the same endpoint cost. Using (8) for the remaining lengths costs $O_{b,d}(X/L^{3/2})$ since $\sum_a (|a-M|+1)G_L(a)\ll_b \sqrt L$. Extending the Gaussian sum beyond the central range costs a smaller error by increasing $A$ if needed. Comparing each unit interval with its lattice weight shows that the sum differs from the Gaussian integral by $O_b(L^{-1/2})$ uniformly in both thresholds, since the supremum and total variation of $G_L$ are $O_b(L^{-1/2})$. This gives the main term
$$
 \sum_k\frac{\xi_k}{dM}
    \left(\Phi\!\left(\frac{gF(X)/b^k-M}{W}\right)
          -\Phi\!\left(\frac{gF(X_0)/b^k-M}{W}\right)\right)
\tag{9}
$$
over $k\ge0$ with $\xi_k\in[X_0/C,CX]$. We can take $C$ large enough to include the centers at $K,K+1$ whenever those suffixes are nonnegative, since $F(\xi_k)/F(X)=b^{k-z}$ lies in $[1/b,b]$ for these two values of $k$.

The lower-end CDF terms in (9) cost $O_{b,d}(X_0/L)$ from centers of size $O_{b,d}(X_0)$. For larger centers they are exponentially small in $L$, because (7) bounds the elasticity below and $F(X_0)/F(\xi_k)\le1/2$ beyond a fixed multiple of $X_0$. Integration of (7) between $X$ and $\xi_k$ shows that
$$
                    \xi_k=XB^{k-z}\big(1+O_{b,d}(\ln L/L)\big)
$$
throughout the rank range. Replacing the weights in (9) by this geometric approximation costs $O_{b,d}(X\ln L/L^2)$. At $k\le K-1$ the upper-end probability equals $1+O_b(e^{-c_bL})$, and at $k\ge K+2$ it is $O_b(e^{-c_bL})$, since its argument is $(M/W)(b^{z-k}-1)$. If $0\le k\le K-1$ is absent from the center range, then $M b^k/g<F(X_0/C)$. Equation (7) then bounds $XB^{k-z}$ by $O_{b,d}(X_0)$, so restoring all such terms costs $O_{b,d}(X_0/L)$ by geometric summation. At $k=K,K+1$ the upper terms are exactly $\Phi(u_0),\Phi(u_1)$. This proves (2), including the restriction to nonnegative suffix lengths.

For prime outputs $\operatorname{li}^{-1}(X)=X\ln X(1+O(\ln L/L))$. The resulting change of phase is $O(\ln L/L)$. The main term in (2), divided by $X/(dM)$, has derivative $O_{b,d}(\sqrt L)$ on each unit phase interval. At a phase $z=h\in\mathbb Z$, the suffix $k=h$ has the same weight and Gaussian argument in both one-sided formulas if $h\ge0$. All other changes across the integer replace saturated Gaussian probabilities by their endpoint limits or add or remove exponentially small tails. This also applies when suffix zero first enters. Thus the change costs $O_b(X\ln L/L^{3/2})$ in (2).

The interval argument for (9) also applies to two endpoints on the same scale in the padded block. At a suffix center $\xi_k\asymp X$, take endpoints $\xi_k(1+\sigma t/(d\mu\sqrt L))$ for fixed bounded $t=t_1,t_2$ with $t_1<t_2$. Equation (7) makes the standardized arguments $t+O_{b,d}(L^{-1/2})$. The contribution at that suffix is $\xi_k/(dM)$ times $\Phi(t_2)-\Phi(t_1)$, with the error from (2).

### Extension to slowly varying factors

Formula (2) also holds for any eventually positive $C^1$ function $F$ satisfying $xF'(x)/F(x)=d+O(1/\ln x)$ for fixed $d>0$, and any output $U_n=F(n)(1+O((\ln n)^{-4}))$. The constants may depend on these bounds and remain independent of $g$. The lower bound on $xF'(x)/F(x)$ makes $F$ eventually strictly increasing and unbounded. The assumptions give (7) and the endpoint substitution with $D=4$, so the proof of (2) applies on that increasing branch. The examples include $F(x)=x^d(\ln x)^\lambda P(\ln\ln x)$ for fixed real $\lambda$ and a positive $C^1$ periodic function $P$. Its logarithmic derivative with respect to $\ln x$ is $d+(\lambda+P'(\ln\ln x)/P(\ln\ln x))/\ln x$.

## The exact identity case $g=d=1$

Write $\ell_b(a)$ for the natural base-$b$ digit length of a positive integer $a$. In the unscaled identity output $U_n=n$, fix a target $a$ with $r=\ell_b(a)$ and an index length $L\ge r$. Every index of length $L$ beginning with $a$ has the form $n=a b^{L-r}+u$ for an $L-r$-digit suffix $u$ padded with zeros. Its digit sum is $s_b(a)+s_b(u)$. Thus $s_b(n)=a$ exactly when $s_b(u)=a-s_b(a)$, and the full-block count for this target is
$$
 \big[z^{\,a-s_b(a)}\big](1+z+\cdots+z^{b-1})^{L-r}.
\tag{10}
$$
It is positive precisely when $0\le a-s_b(a)\le(b-1)(L-r)$, since every digit sum in that range occurs. At cutoff $X$ retain the suffixes with $0\le u<b^{L-r}$ and $u<X-a b^{L-r}$. For an integer cutoff inside the suffix range, scan its padded word from left to right. Each first strictly smaller digit leaves a free suffix whose remaining digit sum is counted by the same polynomial. A real cutoff gives the same test with its ceiling.

Suppose $M=b^j+uW+o(\sqrt L)$ for integers $j$ and fixed real $u$. Formula (4) gives the complete-block count
$$
              b^{L-j}\Phi(-u)+b^{L-j-1}\Phi(u)+o(b^L/L).
\tag{11}
$$
Indeed the signed phase displacement from the nearest integer is $-uW/(M\ln b)+o(L^{-1/2})$. The normalized limit in (3) is $1/(b-1)+\Phi(-u)$. Multiplying by $(b^L-b^{L-1})/M$ and using $M\sim b^j$ gives (11). Every fixed $u$ occurs along a sequence obtained by rounding $b^j/\mu+(u\sigma/\mu)\sqrt{b^j/\mu}$ to an integer digit length. If $\min_{j\ge0}|M-b^j|/\sqrt L\to\infty$, choose $j$ with $b^j<M<b^{j+1}$. The two Gaussian terms in (4) tend to $1$ and $0$, and $b^{-r_L}=M/b^{j+1}$. The complete-block count is then asymptotic to $b^{L-\ell_b(\lfloor M\rfloor)}$.

## Sources and scope

Central and local limit theorems for digit sums are classical. The radix-block decomposition in (6) retains the rank interval needed in (8)–(9). The digit sum in all these formulas is taken at the index $n$, and the proof uses an eventually increasing comparison function for the output. Related work of Drmota, Mauduit and Rivat concerns digit sums of the output values themselves, including primes and polynomial values. [Drmota and Gajdosik, *The distribution of the sum-of-digits function*](https://www.numdam.org/item/JTNB_1998__10_1_17_0/), [Drmota, Mauduit and Rivat, *Primes with an average sum of digits*](https://www.cambridge.org/core/journals/compositio-mathematica/article/primes-with-an-average-sum-of-digits/A8AC851200C18292E52B4DD11628DB49), [Drmota, Mauduit and Rivat, *The sum-of-digits function of polynomial sequences*, author copy](https://www.dmg.tuwien.ac.at/drmota/dmr6.pdf)

Eric Angelini and Carole Dubois gave the decimal sequences A352438 and A352440, which use the sums of the last two and the last three digits, respectively. Their two-digit and three-digit entries, respectively, agree with (10). The number $1001$ is in both sequences because each terminal sum is $1$. Its whole digit sum is $2$, so it fails the prefix test in (1). [OEIS A352438](https://oeis.org/A352438), [OEIS A352440 table](https://oeis.org/A352440/list)

## Exact finite checks

All cutoffs below are strict. The finite checks compared direct scans with counts on the exact cells from (1). For each $a,k$ and each endpoint value $V=a b^k$ or $(a+1)b^k$, find the first eligible rank with $gU_n\ge V$, using the cutoff as a sentinel. For powers of integral degree and rational $g$, this uses bisection with integer cross multiplication. For primes it uses binary search in a sieved prime list. The number of ranks of digit sum $a$ between the two endpoints is the difference of two counts below a single endpoint. Each of those counts uses the padded-digit scan following (10), starting with required sum $a$ and reducing it as each digit is fixed. Summing over all $a,k$ gives the displayed counts. The checks included 432 half-open cell edges, 76 cutoff comparisons for integer powers in bases 2, 3 and 10, and 16 prime cutoff comparisons.

| Decimal output before flooring | $n<10^3$ | $n<10^4$ | $n<10^5$ | $n<10^6$ |
| --- | ---: | ---: | ---: | ---: |
| $n$ | 37 | 156 | 1,275 | 12,394 |
| $n^2$ | 19 | 192 | 1,896 | 17,428 |
| $7n^2/3$ | 56 | 315 | 1,642 | 11,432 |
| $n^3/5$ | 46 | 238 | 1,403 | 12,874 |

| Radix | Prime output before flooring | $n<10{,}000$ | $n<12{,}345$ | $n<30{,}000$ |
| ---: | --- | ---: | ---: | ---: |
| 2 | $p_n$ | 2,534 | 3,051 | 6,838 |
| 2 | $7p_n/3$ | 2,419 | 3,036 | 6,298 |
| 10 | $p_n$ | 135 | 293 | 1,026 |
| 10 | $7p_n/3$ | 411 | 421 | 444 |

- For the sublinear output $7\sqrt n/3$, scanning with integer square roots and counting cells by squaring their inequalities agree. There are 2,766, 1,558 and 672 hits at $n<12{,}345$ in radices 2, 3 and 10.
- At the binary cutoff $X=2^{256}$ with $d=2$, take $g=M/X^2$, so $K=0$ in (2). Exact digit DP puts $dM N(X;g)/X$ between $1/3$ and $2/5$. At half that multiplier the normalized count is below $10^{-6}$.
- In the binary identity case near $M=1024$, (10) counts the contributions of the 10- and 11-digit target words separately. On dividing each by its suffix capacity, the two counts at $L=2048$ are both between $2/5$ and $3/5$ by exact rational comparison, about $0.451684$ and $0.479040$. At $L=1960$ the first exceeds $9/10$ and the second is below $1/10$. At $L=2136$ these inequalities are reversed.
