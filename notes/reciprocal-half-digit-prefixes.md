# The half-digit boundary for reciprocal words

Fix an integer base $b\ge2$. For a positive real, read its significant digits from the first nonzero digit, ignoring the radix point. Use the terminating expansion at a radix rational, with zeros available after its last digit. The full ordinary word of an integer $n\ge1$ prefixes $g/n$, with $g>0$, exactly when

$$
n^2\le gb^k<n(n+1)\qquad\text{for some }k\in\mathbb Z.
\tag{1}
$$

Indeed $n\le b^k(g/n)<n+1$ says that the integer part of the shifted reciprocal is $n$, so its digits are the leading word in question. Conversely one can place the radix point immediately after a matching word to obtain this inequality.

## The defect intervals

At each exponent $k$ with $x_k=\sqrt{gb^k}\ge1$, let $L_k$ be the indicator of (1) at that exponent and let $I_k=\mathbf 1_{\{\{x_k\}<1/2\}}$. The only possible integer in (1) is $n=\lfloor x_k\rfloor$, since $n(n+1)<(n+1)^2$. Because $(n+1/2)^2=n(n+1)+1/4$, a literal hit implies $I_k=1$. Call $I_k=1$ and $L_k=0$ a defect. With $N=2n+1$ and $D_k=N^2-4gb^k$, the exact tests for a defect are

$$
gb^k\in[n(n+1),(n+1/2)^2)
\quad\Longleftrightarrow\quad
0<D_k\le1
\quad\Longleftrightarrow\quad
g\in\left[\frac{N^2-1}{4b^k},\frac{N^2}{4b^k}\right).
\tag{2}
$$

Conversely every odd $N\ge3$ satisfying (2) gives a defect with $n=(N-1)/2$. The lower endpoint is included and the upper endpoint is excluded. On a fixed compact interval of positive multipliers, each defect interval has length $1/(4b^k)$, there are $O(b^{k/2})$ of them, and the distance between consecutive centers is $(N+1)/b^k\asymp b^{-k/2}$.

For $g=1$, a defect occurs exactly at $k=1$ in bases $b=n(n+1)$ with $n\ge1$. The lower endpoint $n(n+1)$ is at least two, so $k\le0$ is excluded. For $k\ge1$, the only integer in $[n(n+1),n(n+1)+1/4)$ is $n(n+1)$ itself. If $b^k=n(n+1)$, coprimality makes $n$ and $n+1$ both positive $k$th powers. Consecutive positive powers are impossible for $k\ge2$, since $(u+1)^k-u^k>1$ for $u\ge1$. At $k=1$ the equality gives a defect by (2). For nonsquare $b$, the unscaled half-digit predictions on odd exponents still depend on the orbit $\{b^\ell\sqrt b\}$, where $k=2\ell+1$. [OEIS A002378, the pronic numbers](https://raw.githubusercontent.com/oeis/oeisdata/main/seq/A002/A002378.seq)

## Infinitely many defects

On every nonempty open interval of positive multipliers, the set of $g$ with infinitely many defects has Hausdorff dimension $1/2$ and infinite $1/2$-dimensional Hausdorff measure. It contains a dense $G_\delta$, and every algebraic $g>0$ has only finitely many defects.

For the dimension upper bound, cover the limsup on a compact interval by the tails of the level covers in (2). The sum of their lengths to the power $s$ converges for $s>1/2$. For the lower bound use closed intervals centered inside the defect intervals, of radius one quarter their length. Enlarging these radii $t$ to $C t^{1/2}$ covers each compact interior interval at all sufficiently late levels, by the spacing above and a sufficiently large fixed $C$.

We use the one-dimensional mass transference principle. Suppose closed intervals $J_i$ of radii $t_i\to0$, enlarged to radii $C f(t_i)$ at the same centers, have a limsup of full Lebesgue measure on an open interval. Then $\mathcal H^f(J\cap\limsup_i J_i)=\mathcal H^f(J)$ for each subinterval $J$ there, provided $f$ is a Hausdorff gauge and $f(t)/t$ is monotone near zero. One can localize the theorem by adding finer grids of original intervals outside the given open interval, whose enlargements eventually cover each compact subinterval of its exterior. The added original intervals are disjoint from the open interval. The conclusion is infinite measure on each subinterval when $f(t)/t\to\infty$, and the constant $C$ only rescales the gauge. This applies with $f(t)=t^{1/2}$. The open interiors also have dense tail unions, which gives a dense $G_\delta$ by the Baire category theorem. [Beresnevich and Velani, Theorem 2](https://arxiv.org/pdf/math/0412141)

For algebraic $g$, write $k=2\ell+j$ with $j\in\{0,1\}$ and fix one parity. Then $\theta=\sqrt{gb^j}$ is algebraic, and (2) implies

$$
0<\frac{N}{2b^\ell}-\theta
=\frac{D_k}{4b^{2\ell}\big(N/(2b^\ell)+\theta\big)}
=O_g(b^{-2\ell}).
$$

If $\theta$ is rational with denominator $c$, a nonzero difference has magnitude at least $1/(2cb^\ell)$. If $\theta$ is irrational, each reduced denominator $q$ of $N/(2b^\ell)$ is at most $2b^\ell$, with every prime divisor in the fixed prime set dividing $2b$. In an infinite sequence the denominators would tend to infinity because the fractions converge to an irrational. The displayed error is $O_g(q^{-2})$ and eventually less than $q^{-3/2}$. Ridout's theorem on restricted denominators rules out infinitely many such approximations to an algebraic irrational. [Ridout, *Rational approximations to algebraic numbers*](https://www.cambridge.org/core/journals/mathematika/article/abs/rational-approximations-to-algebraic-numbers/9B22B10EFDE4FFC405FCAAFB12C67D3C)

## Two defects at a fixed gap

Fix any integer $h\ge1$ and put $B=b^h$. The set of multipliers admitting defects at both $k$ and $k+h$ for infinitely many $k$ has the following properties on every nonempty open interval of positive multipliers. Write $f_\nu(t)=(\ln(1/t))^{-\nu}$ near $t=0$.

| $B$ | Recurring defect pairs |
| --- | --- |
| Nonsquare | Residual, of Hausdorff dimension zero, with infinite $\mathcal H^{f_1}$ measure and zero $\mathcal H^{f_\nu}$ measure for every $\nu>1$ |
| Even square | Empty. On every compact interval of positive multipliers, all sufficiently late pairs are impossible |
| Odd square | Residual, of Hausdorff dimension $1/2$, with infinite $1/2$-dimensional Hausdorff measure |

**Proof.** For a defect pair let $N,M$ be the respective odd integers in (2). Then

$$
H=M^2-BN^2=D_{k+h}-BD_k\in[1-B,0]\cap\mathbb Z.
\tag{3}
$$

The bounds follow from $-B<D_{k+h}-BD_k<1$. If $B=a^2$, the bound on $(M-aN)(M+aN)$ forces $M=aN$ for large $N$. This is impossible for even $a$. For odd $a$, the condition at both exponents is exactly $0<D_k\le B^{-1}$ at those large levels. The converse uses $M=aN$ in (2), which gives $D_{k+h}=BD_k$. These cells retain the excluded upper endpoint in (2) and have $B^{-1}$ times the original length. They have the same center spacing up to constants and the same dimension and measure proof as the single defects.

Suppose $B$ is nonsquare. Then $H\ne0$. On a fixed compact positive interval for $g$, put $Y=b^{k/2}$. Every pair has $N\asymp Y$ and

$$
\left|\frac{M}{N}-\sqrt B\right|
=\frac{|H|}{N^2(M/N+\sqrt B)}=O(Y^{-2}).
$$

Distinct slopes with denominators $O(Y)$ are separated by at least a constant times $Y^{-2}$. A given reduced slope occurs only boundedly often, since $\gcd(M,N)^2$ divides the bounded nonzero integer $H$. Thus there are $O(1)$ pairs per level on the compact interval. Each pair contributes an interval of diameter at most $1/(4b^k)$. Summing over $k$ gives zero $s$-dimensional measure for every $s>0$, and zero $\mathcal H^{f_\nu}$ measure for every $\nu>1$.

For the lower bound, take a positive unit $\lambda=u+v\sqrt B>1$ of norm one with integer $u,v>0$, $u$ odd and $v$ even. Lagrange's theorem for Pell's equation supplies a positive solution, and squaring its unit makes the first coefficient odd and the second even. Define $M_j,N_j$ by

$$
M_j+N_j\sqrt B=(1+\sqrt B)\lambda^j .
$$

The coefficients stay odd and have $M_j^2-BN_j^2=1-B$. For $j\ge1$, both are at least three. For these coefficients the pair condition is exactly $(B-1)/B<D_k\le1$, since $D_{k+h}=BD_k+1-B$. Its multiplier interval is

$$
\left[\frac{N_j^2-1}{4b^k},\frac{N_j^2-1+1/B}{4b^k}\right).
\tag{4}
$$

[Conrad, *Pell's equation II*, Theorem 2.3](https://kconrad.math.uconn.edu/blurbs/ugradnumthy/pelleqn2.pdf)

In the coordinate $s=\log_b g$, the interval in (4) has center $j\alpha+c-k+O_B(\lambda^{-2j})$ and length comparable to $\lambda^{-2j}$, where $\alpha=2\log_b\lambda$ and $c$ is a fixed real constant. This follows by subtracting the conjugate to obtain $N_j=(1+\sqrt B)\lambda^j/(2\sqrt B)+O_B(\lambda^{-j})$ and then taking the logarithms of the endpoints. The angle $\alpha$ is irrational. If $\alpha=p/q$ with $q\ge1$, then $\lambda^{2q}=b^p$ is rational, while conjugation takes it to $\lambda^{-2q}$, a contradiction. Irrational rotation and the integer translations by $-k$ therefore make the union of interiors of every sufficiently late tail dense on the $s$-line. In any bounded $s$-interval, $k=j\alpha+O(1)$ tends to infinity. The intersection of the open tail unions gives the residual claim.

For $\mathcal H^{f_1}$, let $p/Q$ be a continued fraction convergent of $\alpha$. As $j$ ranges from $Q$ to $2Q-1$, the points $j\alpha\bmod1$ have mesh $O(1/Q)$. Indeed among the first $Q$ multiples, those of $p/Q$ are exactly the $1/Q$ grid and the corresponding multiples of $\alpha$ are within $1/Q$, using $|\alpha-p/Q|<1/Q^2$. The block beginning at $Q$ is a translate of the first block. The errors $O_B(\lambda^{-2j})$ in the interval centers are smaller than this mesh. Take closed inner intervals of radii $t_j\asymp\lambda^{-2j}$. Enlarging to radii $C/\ln(1/t_j)$ for a sufficiently large fixed $C$ covers each compact interior $s$-interval at each sufficiently large convergent block, because $\ln(1/t_j)\asymp Q$ there. Mass transference gives infinite $\mathcal H^{f_1}$ measure locally. On compact positive multiplier intervals the logarithm is bi-Lipschitz, and $f_\nu(C't)/f_\nu(t)\to1$ for each $C'>0$, so the gauge statements hold in $g$ as well. $\square$

## Consecutive defects

For nonsquare $b$ the sharp late ceiling on consecutive defects is two. For $b=a^2$ with even $a$ it is one. For $b=a^2$ with odd $a$, at all sufficiently large starting exponents $k$ on a compact positive multiplier interval, a run of at least $r$ defects starting at $k$ occurs exactly when the odd $N\ge3$ in (2) satisfies

$$
0<D_k\le b^{1-r},\qquad r\ge1.
\tag{5}
$$

The starting threshold holds for every integer $r$ at once. For each $\tau\ge0$, the multipliers with a run of length at least $1+\lfloor\tau k\rfloor$ starting at infinitely many $k$ have local dimension $1/(2(1+\tau))$ and infinite Hausdorff measure at that dimension. There is also a residual set of dimension zero on which the ratio of run length to starting exponent is unbounded along a sequence of starts tending to infinity.

To prove the nonsquare ceiling, apply (3) to the first and third defects of any putative run of three. At large $k$, the odd integer for the third would have to be $bN$ and $D_k\le b^{-2}$. The middle defect then gives $-1<D_{k+1}-bD_k<1$. This integer must be zero, so its odd coordinate would have square $bN^2$, impossible for nonsquare $b$. The nonsquare case of the fixed-gap theorem at $h=1$ gives infinitely many pairs on a residual set, proving sharpness. For an even square, the fixed-gap theorem excludes adjacent defects and the single-defect theorem gives the sharpness of the ceiling.

For odd $a$, each adjacent pair starting at a sufficiently late level forces the next coordinate to be $a$ times the previous one. The same threshold works for all pairs at or after $k$ by the compact-interval bounds on $N$. Conversely the odd choices $a^i N$ at steps $i=0,\ldots,r-1$ give defects precisely when $0<b^iD_k\le1$ throughout, which proves (5). With $r=1+\lfloor\tau k\rfloor$, these cells have width $b^{-k-\lfloor\tau k\rfloor}/4$ on a grid of spacing comparable to $b^{-k/2}$. The upper cover sums at every exponent above $1/(2(1+\tau))$, and enlargement to radii $C t^{1/(2(1+\tau))}$ covers compact interior intervals, giving the critical measure by mass transference. The tail unions of interiors are dense. Intersecting the resulting dense $G_\delta$ sets over positive integer $\tau$ yields the residual set of dimension zero and the stated unbounded ratios.

## Finite patterns for almost every multiplier

For Lebesgue-almost every $g>0$, all finite binary patterns in $L_k$ have limiting frequencies. If $b=a^2$, they are the probabilities of a stationary symmetric two-state Markov chain with stay probability

$$
p_a=
\begin{cases}
1/2,&a\text{ even},\\
(a+1)/(2a),&a\text{ odd}.
\end{cases}
\tag{6}
$$

A nonempty string of length $m$ with $s$ equal adjacent pairs has probability $\tfrac12 p_a^s(1-p_a)^{m-1-s}$. If $b$ is nonsquare, the two parity subsequences have the pattern probabilities of independent copies of the chain with stay probability $p_b$. For a finite string, multiply the two probabilities for its parity substrings, giving an empty substring probability one. In both cases

$$
\#\{1\le n\le X:\text{the full word of } n\text{ prefixes }g/n\}
\sim\log_b X.
\tag{7}
$$

**Proof.** On each compact positive multiplier interval the sum of the total lengths of the defect cells is finite, by the count and width in (2). Borel–Cantelli then gives $I_k=L_k$ at all but finitely many levels for almost every $g$.

Put $x=\sqrt g$. In a square base the predicting phases are $a^k x\bmod1$. In a nonsquare base, group even and odd levels into pairs and use the torus orbit $b^\ell(x,\sqrt b\,x)\bmod1$. For a nonzero integer frequency $(m_1,m_2)$ the scalar $\omega=m_1+m_2\sqrt b$ is nonzero. On any compact $x$-interval $J$ the exponential sum

$$
S_T(x)=\sum_{\ell=0}^{T-1}\exp(2\pi i\omega b^\ell x)
$$

satisfies $\int_J|S_T(x)|^2\,dx=O_{J,\omega,b}(T)$. The diagonal terms contribute $|J|T$ and each off-diagonal integral is bounded by a constant times $1/|\omega(b^v-b^u)|$ for $v>u$. The sum of the latter terms is finite because $b^v-b^u\ge(1-1/b)b^v$. Chebyshev's inequality and Borel–Cantelli give $S_T(x)/T\to0$ almost surely along $T=j^2$. The at most $2j+1$ additional summands between consecutive squares give convergence for all $T$. Weyl's criterion and countability of the frequencies give equidistribution on the full two-dimensional torus. The same argument with $a$ in place of $b$ and a nonzero scalar integer frequency gives the square-base circle law. On compact positive intervals the change between $x$ and $g$ preserves null sets.

A pattern of finitely many half-interval tests under the map $t\mapsto at\bmod1$ has a finite set of boundary points. On the product torus the corresponding pattern sets have boundary of measure zero. Equidistribution therefore gives the pattern probabilities of uniform phases. In the nonsquare case an odd starting index uses the ordered pair $(y,bx\bmod1)$ in place of $(x,y)$ for a uniform torus point, which has the same product law. The resulting frequencies hold simultaneously for all finite patterns, and changing finitely many predictions to the literal indicators leaves those frequencies unchanged.

For a uniform circle point, conditional on its image $u=at\bmod1$, the preimages $(u+j)/a$, $0\le j<a$, are equally likely, as follows from the change of variables on each branch. Conditioning also on later images adds no information once $u$ is known. When $a$ is even, exactly half the preimages lie below $1/2$. When $a$ is odd, the middle preimage is below $1/2$ precisely when $u<1/2$, and the other preimages divide equally across the two halves. Reading the half-interval states backwards therefore has stay probability (6) and uniform marginals. Its symmetric transition matrix gives the same product formula in forward order. The two uniform coordinates in the nonsquare law give independent chains with the map of radix $b$.

Finally, a hit integer $n$ occurs at at most one exponent, since the half-open interval in (1) has endpoint ratio $1+1/n\le b$. For $x_k\ge1$, the condition $\lfloor x_k\rfloor\le X$ is exactly $x_k<\lfloor X\rfloor+1$. Hence the last possible exponent differs from $2\log_b X-\log_b g$ by $O(1)$, and the limiting hit frequency in $k$ is $1/2$ by the one-state marginal. This proves (7). $\square$

## Exact checks

| Check | Range or number of cases |
| --- | --- |
| Significant digits on both sides of the boundaries in (1) and (2) | 5,184 rational probes in bases $2,3,4,6,9,10$ |
| Defects at $g=1$ | Bases 2 through 200, exponents 1 through 80 |
| Pell pair interval (4), including absence of a third defect at the same gap for the tested pairs | 280 rational probes, seven choices of $(b,h)$ |
| Square-base parity and widths in (5) | 288 rational probes with $r\in\{1,2,3,8\}$ |
| Pattern probabilities | 630 circle-cylinder and 420 product-cylinder comparisons |

The boundary checks extract significant digits by successive integer division of a rational numerator by its denominator. For the probability checks, a word of length $m$ under the radix-$a$ circle map is constant between grid points of denominator $2a^{m-1}$. Counting grid intervals by their midpoints gives exact probabilities. The product checks use the corresponding rectangular grid for the two parity substrings.

[Repository](https://github.com/nikitamgrimm/math)
