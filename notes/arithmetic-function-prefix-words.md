# Moving prefix words in totients, divisor sums and prime products

Fix an integer radix $b\ge2$ and a multiplier $g>0$. A positive integer $a$ is a full prefix of $\lfloor gU\rfloor$ if the entire base-$b$ word for $a$ starts the base-$b$ word for $\lfloor gU\rfloor$. Equivalently, some integer $k\ge0$ satisfies
$$
                      a b^k\le gU<(a+1)b^k.
\tag{1}
$$
Both endpoints are integers, so (1) applies before or after flooring $gU$. The intervals for different $k$ are disjoint, including when an upper endpoint coincides with the next lower endpoint. This convention retains the literal word at a radix boundary. Write $\ln$ for the natural logarithm and $\log_b$ for the logarithm to base $b$.

For $U_n=\varphi(n)$ or $\sigma(n)$, the number of hits with target $\lfloor c(\ln n)^\alpha\rfloor$ has a continuous, nonconstant periodic coefficient for every fixed $c,\alpha,g>0$. For the primorial of rank $j$ and the lcm through the $j$-th prime, the count has a constant coefficient for power targets $\lfloor c j^\alpha\rfloor$ with $0<\alpha<1/3$ and $0<\alpha<1/4$, respectively. [Math repository](https://github.com/NikitaMGrimm/math)

## Totient and divisor-sum outputs

Write $\varphi$ for Euler's totient and $\sigma$ for the sum of positive divisors. For each prime $p$, let $V_p$ be an independent nonnegative integer-valued random variable with
$$
 \Pr(V_p\ge h)=p^{-h},\qquad h\in\mathbb Z_{\ge0}.
$$
For $U=\varphi$ or $\sigma$, put
$$
 R=\prod_p C_p(V_p),\qquad
 C_p(h)=
 \begin{cases}
  (1-p^{-1})^{\mathbf 1_{h\ge1}},&U=\varphi,\\
  \displaystyle\sum_{i=0}^h p^{-i},&U=\sigma.
 \end{cases}
$$
The product converges almost surely to a finite positive value since $\mathbb E\sum_p|\ln C_p(V_p)|\ll\sum_p p^{-2}$. Define the one-periodic function
$$
       G_{b,U}(t)=\frac{b}{b-1}\,
                     \mathbb E\, b^{-\{t+\log_b R\}}.
\tag{2}
$$

**Theorem 1.** Fix $c,\alpha,g>0$, let $f(x)=c(\ln x)^\alpha$, and take $U_n=\varphi(n)$ or $\sigma(n)$. The number $N_g(Y)$ of full $\lfloor f(n)\rfloor$ prefixes of $\lfloor gU_n\rfloor$ at $n\le Y$ satisfies
$$
 N_g(Y)=\frac{Y}{c(\ln Y)^\alpha}
        \left(G_{b,U}\!\left(\log_b\frac{gY}{c(\ln Y)^\alpha}\right)+o(1)\right).
\tag{3}
$$
The function in (2) is continuous and nonconstant, with mean $1/\ln b$. In particular the normalized count $N_g(Y)c(\ln Y)^\alpha/Y$ has distinct lower and upper limits even for $g=1$. Its set of accumulation values is the range of $G_{b,U}$.

### Averaging the arithmetic factors on short intervals

Write $L=\ln Y$, fix $Y_0=Y/L^{\alpha+3}$, and set $\delta=L^{-2\alpha-3}$ and $z=L^{4\alpha+10}$. Let $v_p(n)$ denote the exponent of $p$ in $n$. For $p\le z$, cap this valuation at $K_p=\lceil\ln z/\ln p\rceil$. For each capped profile $\mathbf e=(e_p)$, allow any union $J(\mathbf e)\subseteq[Y_0,Y]$ of $L^{O(1)}$ intervals. The joint geometric law for the capped valuations gives the following estimate for each fixed $B>0$.
$$
 \sum_{n\le Y}\mathbf 1_{n\in J((\min(v_p(n),K_p))_{p\le z})}
      =\mathbb E\,|J((\min(V_p,K_p))_{p\le z})|+O_B(Y L^{-B}),
\tag{4}
$$
where $|\cdot|$ denotes length and the constant can depend on the bounds on the number of intervals.

For a proof take $D=\lfloor C\ln L\rfloor$ for a sufficiently large fixed $C$ and write $T=\sum_{p\le z}1/p\le1+\ln z$. Both in the arithmetic sample and in the model, the proportion with more than $D$ nonzero valuations is bounded by $T^{D+1}/(D+1)!$. In the sample this follows by bounding the indicator by the sum of indicators of divisibility by products of $D+1$ distinct primes, then counting multiples. In the model use independence. A profile with at most $D$ nonzero entries has $d=\prod p^{e_p}$, and its condition is $d\mid n$ and $p\nmid n/d$ at each prime with $e_p<K_p$. This gives model probability $d^{-1}\prod_{e_p<K_p}(1-1/p)$. Bonferroni truncation at adjacent orders $D,D+1$ counts the condition in the union $J(\mathbf e)$, using counts of multiples of $d\prod_{p\in S}p$ with $|S|\le D+1$. Replacing each such count by the length divided by that modulus costs $O(L^{O(1)})$ per summand. The total number of profiles and summands is $\exp(O((\ln L)^2))=Y^{o(1)}$. The remaining difference in each main term is bounded by $(Y/d)T^{D+1}/(D+1)!$. Summing this over profiles costs at most $\sum d^{-1}\le\prod_{p\le z}(1-1/p)^{-1}\le e^{2T}$. As $T=O(\ln L)$, increasing $C$ yields (4).

The omitted primes contribute at most $O(\sum_{p>z,\ p\mid n}1/p)$ to the arithmetic log ratio, with $V_p\ge1$ in place of $p\mid n$ in the model. The arithmetic mean and the model expectation of these bounds are $O(1/z)$. For $\sigma$, the deterministic sum of errors from capped valuations at $p\le z$ is $O(\sum_{p\le z}p^{-K_p-1})=O((\ln z)/z)$. The cap leaves the totient factors exact. Thus outside a proportion $O(1/(z\delta))$, the full log ratio is within $O(\delta)$ of the capped one.

For a fixed ratio $r>0$, write $J_Y(r)$ for the set of $x\in[Y_0,Y]$ with $\lfloor f(x)\rfloor\ge1$ and
$$
             \lfloor f(x)\rfloor b^k\le g r x
                <(\lfloor f(x)\rfloor+1)b^k\quad\text{for some }k\ge0.
\tag{5}
$$
The set is a union of $L^{O(1)}$ intervals uniformly in $r$. Indeed there are $O(L^\alpha)$ target values and, for each target, at most $O(\ln L)$ suffixes whose cells meet $[Y_0,Y]$. A change $O(\delta)$ in $\ln r$ can alter (5) only in multiplicative $O(\delta)$-neighborhoods of the cell endpoints. For a fixed target, the sum of their lengths inside $[Y_0,Y]$ is $O(Y\delta)$ by geometric summation. All endpoint neighborhoods together have length $O(Y\delta L^\alpha)$ and are again a union of $L^{O(1)}$ intervals. Apply (4) to the success cells and to these neighborhoods, and use the tail bound in both averages. The indices below $Y_0$ contribute $O(Y_0)$. This gives
$$
                N_g(Y)=\mathbb E\,|J_Y(R)|+O(YL^{-\alpha-1}).
\tag{6}
$$

### The smooth crossing and its floor jumps

Let $F(x)=x/f(x)$, which is increasing for $\ln x>\alpha$. For a fixed $R$ and $k$ write $t_k=b^k/(gR)$ and $x_k=F^{-1}(t_k)$ when the inverse exists on this branch. A point $x$ satisfying (5) at $k$ has $x/t_k=f(x)+O(1)$. Since $F'(x)=(1-\alpha/\ln x)/f(x)$, the center is defined for every such late hit and satisfies
$$
 |x-x_k|\ll t_k,\qquad x_k\asymp x,\qquad
             |f(x)-f(x_k)|\ll1/L.
\tag{7}
$$
The last bound holds whenever $|x-x_k|\le C_0t_k$ for fixed $C_0$ at these scales. Write $\|u\|$ for the distance from $u$ to the nearest integer. If $\|f(x_k)\|$ exceeds a sufficiently large constant times $1/L$, the floor is constant throughout this interval. The literal cell is then $[\lfloor f(x_k)\rfloor t_k,(\lfloor f(x_k)\rfloor+1)t_k)$, of length $t_k$ and containing $x_k$. The upper endpoint $Y$ can cut this cell only when $|x_k-Y|\ll t_k$. At a floor jump or a cutoff the interval $|x-x_k|\le C_0t_k$ still bounds the contribution by $O(t_k)$.

The sum of corridor lengths is $O(\sum_{t_k\ll F(Y)}t_k)=O(F(Y))$ uniformly in $R$. For each fixed $0<\varepsilon<1$, the centers below $\varepsilon Y$ contribute $O(F(\varepsilon Y))=(O(\varepsilon)+o(1))F(Y)$. The same bound holds for all terms with $t_k\le F(\varepsilon Y)$ in the geometric sum over integer $k$. Taking $R$ in a fixed compact positive interval leaves $O_{\varepsilon}(1)$ relevant values of $k$, with a constant also depending on that interval. They are positive for large $Y$, and their centers have $\ln x_k\asymp L$ throughout the compact interval. The removed $R$ have total expected contribution $O(F(Y)\Pr(R\text{ outside the compact interval}))$. Thus it suffices to exclude the floor-jump and upper-cutoff conditions with probability $o(1)$ for each relevant $k$, uniformly in these bounded sets.

The law of $\ln R$ is atomless. To prove this, realize $V_p$ by first activating $p$ with probability $2/p$, then taking a fair bit and using its outcome to decide between 0 and an independent valuation drawn conditionally on being positive. In any finite set of primes condition on the activations, the positive valuation draws and the factors outside the set. The change in $\ln R$ at each active prime has the same strict sign. Thus the subsets of active primes that give any one value are an antichain. With $m$ active primes their probability is at most $2^{-m}\binom m{\lfloor m/2\rfloor}$, by counting maximal chains through each subset. The mean number of active primes tends to infinity by divergence of $\sum_p1/p$, and its variance is at most its mean. The atom bound therefore tends to zero. In particular the supremum of the mass of any interval of length tending to zero also tends to zero, by tightness and compactness.

The upper cutoff $|x_k-Y|\ll t_k$ forces $\ln R$ into an interval of length $O(1/f(Y))$, since $t_k=F(x_k)$. This has probability $o(1)$. For $0<\alpha\le1$, the derivative of $f(x_k)$ with respect to $\ln R$ has magnitude $\asymp L^{\alpha-1}$. Indeed $u=\ln x_k$ satisfies
$$
         u-\alpha\ln u=k\ln b+\ln(c/g)-\ln R.
\tag{8}
$$
On a compact interval of $\ln R$, the range of $f(x_k)$ has bounded diameter $O(L^{\alpha-1})$ for $\alpha\le1$. The condition $\|f(x_k)\|\ll1/L$ therefore restricts $\ln R$ to $O(1)$ intervals of length $O(L^{-\alpha})$ each. Its probability is $o(1)$ by atomlessness.

For $\alpha>1$ put $T_0=L^{\alpha-1}$ and choose a fixed positive integer $J$. Use the disjoint prime ranges
$$
                      T_0^{\,2^{-j-1}}<p\le T_0^{\,2^{-j}},
                           \qquad j=1,\ldots,J .
$$
The prime number theorem and partial summation give $\sum 1/p=\ln 2+o(1)$ in each range. The event that exactly one prime has $V_p=1$ and all others have valuation zero has probability tending to $(\ln 2)/2$. These events are independent between ranges. Condition on this event in a single range and on all valuations outside that range. The selected prime has conditional weights proportional to $1/p$, and $R=r_0(1\pm1/p)$ for a fixed $r_0$. The minus sign is for $\varphi$ and the plus sign for $\sigma$. A compact restriction on $R$ allows a slightly larger compact restriction on $r_0$. [Johnston and Yang, Corollary 1.3 for a prime number theorem with remainder](https://arxiv.org/html/2204.01980v2)

To bound the resonance for the selected prime, consider $\Phi(p)=f(F^{-1}(b^k/(g r_0(1\pm1/p))))$ as a smooth function on a dyadic interval $P\le p\le2P$ in the prime range. Uniformly for relevant $k,r_0$, for every fixed derivative order $m\ge1$,
$$
                      |\Phi^{(m)}(p)|\asymp_m T_0 P^{-m-1},
\tag{9}
$$
with fixed sign. To verify this, solve $u-\alpha\ln u=v+w$, where $v=k\ln b+\ln(c/(g r_0))$ and $w=-\ln(1\pm1/p)$. The solution at $w=0$ has $u\asymp L$. The inverse is analytic for $|w|\le1$ by contraction of $u=v+w+\alpha\ln u$ near that solution. The function $c u(w)^\alpha$ has derivative at zero of size $\asymp T_0$ and uniformly bounded derivatives of size $O_m(T_0)$ there. Hence $\Phi(p)=C_0+C_1/p+O(T_0/P^2)$ with $|C_1|\asymp T_0$, also on complex disks of radius a small multiple of $P$ about points of $[P,2P]$. Cauchy's derivative bounds for the error prove (9).

Choose $m$ to be a nearest integer to $\ln T_0/\ln P$, taking dyadic subintervals with $P\le T_0^{1/2}$. This gives $2\le m\ll_J 1$ and $T_0P^{-m-1}=P^{-\rho}$ with $1/2\le\rho\le3/2$. For $1\le |h|\le P^\eta$ with sufficiently small fixed $\eta>0$, apply $m-2$ van der Corput differences of lengths at most $P^\eta$ to $\mathrm e(h\Phi(p))$, where $\mathrm e(t)=e^{2\pi i t}$. The resulting second derivative is bounded between constant multiples of $P^{-3/2}$ and $P^{-1/4}$. The normalized second derivative bound is $O(P^{-1/8})$ throughout that range, and each differencing diagonal saves a power of $P$. This gives a power-saving exponential sum bound uniformly in the stated $h$, even on subintervals. The Erdős–Turán inequality bounds the number of **integers** $p$ in the interval with $\|\Phi(p)\|\ll1/L$ by $O(P/L+P^{1-\eta_1})$ for some $\eta_1>0$ depending on $J,\alpha$. This upper bound also applies to the primes. [Erdős and Turán](https://users.renyi.hu/~p_erdos/1948-02.pdf), [Graham and Kolesnik, second derivative and differencing bounds](https://beckassets.blob.core.windows.net/product/readingsample/666252/9780521339278_excerpt_001.pdf)

With weights $1/p$, the exceptional count summed over the dyadic subintervals of one prime range is $o(1)$. There are $O(\ln T_0)$ subintervals and all $P$ exceed a fixed positive power of $T_0$. Thus, conditioning on any one of the $J$ events specifying a single prime of valuation 1 and on the data outside its range, the probability of a floor jump is $o(1)$ uniformly. The probability that none of the $J$ events occurs is at most $(1-\tfrac12\ln 2+o(1))^J$. Taking $Y\to\infty$ first and then $J\to\infty$ gives the required $o(1)$.

We can now replace the length in (6) by the sum of $t_k$ over centers below $Y$, with expected error $o(F(Y))$, by taking the compact interval large and $\varepsilon$ small. The geometric sum over all integer $k$ with $t_k\le F(Y)$ is
$$
        \frac{b}{b-1}F(Y)\,b^{-\{\log_b(gRF(Y))\}},
$$
which proves (3).

To see the claims about the coefficient, write $G_{b,U}$ as the expectation of $b^{1-\{t\}}/(b-1)$ translated by $\log_b R$. The latter variable modulo 1 is atomless, so the jump discontinuity of the unaveraged factor gives a continuous averaged function. Its coefficient at Fourier frequency $h$ is $(\ln b+2\pi i h)^{-1}\mathbb E\,\mathrm e(h\log_b R)$. This gives the mean at $h=0$. The expectation is the product of the local expectations, whose deviations from 1 are summable. Each odd prime contributes a nonzero factor since it has a mass $1-1/p>1/2$ at zero valuation. For the totient, at least one of $h=1,2$ gives a nonzero factor at 2 because the two equally weighted phases can cancel at frequency 1 only when they coincide at frequency 2. For the divisor sum, the mass $1/2$ at valuation zero could be cancelled only if all phases at positive valuations were $-1$. Their distinct logarithms converge strictly to a limit, which prevents that for any fixed nonzero frequency. Thus the coefficient is nonconstant. The phase $\log_b(gY/f(Y))$ tends to infinity with successive increments tending to zero, giving the asserted accumulation range.

Schoenberg, Davenport and later authors established the distribution of the underlying arithmetic ratios at fixed thresholds. Equation (6) uses an interval-dependent shrinking test, and (7)–(9) control its moving floor. [Weingartner, *The distribution functions of $\sigma(n)/n$ and $n/\varphi(n)$*](https://www.ams.org/journals/proc/2007-135-09/S0002-9939-07-08771-0/S0002-9939-07-08771-0.pdf)

### Index-sized words and the radical

The sets where $\varphi(n)$ prefixes $n$ or $n$ prefixes $\sigma(n)$ have natural density zero in every fixed radix. Indeed the truncated-valuation argument gives weak convergence of the log ratios to the atomless laws above. Also $n/\varphi(n)\ll\ln\ln n$. To see the bound, split its prime factors at $\ln n$. Partial summation from the prime number theorem with classical remainder bounds the small-prime product by $O(\ln\ln n)$. Among the large primes there are at most $\ln n/\ln\ln n$ factors and each logarithmic contribution is $O(1/\ln n)$. Hence $\varphi(n)\to\infty$. In the two cases (1) forces $\ln(n/\varphi(n))$ or $\ln(\sigma(n)/n)$ within $O(1/\varphi(n))$ or $O(1/n)$ of $(\ln b)\mathbb Z$, respectively. Weak convergence on the circle and the absence of atoms give density zero.

For totient-prefix hits put $r=\operatorname{rad}(n)=\prod_{p\mid n}p$, $d=n/r$ and $t=b^k$. Then $\varphi(n)=d\varphi(r)$, so the exact test is
$$
                      0\le d\big(r-t\varphi(r)\big)<t.
\tag{10}
$$
For $n>1$, equality on the left occurs precisely for binary $n=2^a$, $a\ge1$, and ternary $n=2^a3^h$, $a,h\ge1$, each at $k=1$. If $r$ is odd, $\varphi(r)$ is even. If $r$ has at least two odd prime factors, $4\mid\varphi(r)$ and $4\nmid r$. For $r=2p$ with $p$ odd, $\varphi(r)\mid r$ gives $p-1\mid2$, so $p=3$. The remaining radical $r=2$ gives ratio 2, and $r=6$ gives ratio 3.

For any fixed $r,b$, (10) permits at most the largest radix power $t\le r/\varphi(r)$. Indeed it requires $r/(\varphi(r)+1)<t\le r/\varphi(r)$, an interval of multiplicative width at most 2 with the lower endpoint excluded. Set $D_r=r-t\varphi(r)$ at this candidate. If $D_r=0$ then every $d$ composed of primes dividing $r$ works. If $D_r>0$, exactly those such $d$ with $d\le\lfloor(t-1)/D_r\rfloor$ work. In particular these remainders require $d<t\ll\ln\ln n$. In the binary $k=1$ cell a positive remainder would require odd $n$ with $n-1=2\varphi(n)$, a special case of Lehmer's totient equation. [Lehmer, *On Euler's totient function*](https://doi.org/10.1090/S0002-9904-1932-05521-5), [readable original text](https://www.academia.edu/33588725/I93_2_ON_EULERS_TOTIENT_FUNCTION)

The binary $k=1$ cell for $n$ prefixing $\sigma(n)$ consists exactly of $\sigma(n)=2n$ or $\sigma(n)=2n+1$. These are the perfect and quasiperfect equations. The positive-remainder totient branches across unbounded radicals and the general index-prefix classification for $\sigma$ remain open here.

## Prime-rank products

Let $p_j$ be the $j$-th prime, and put
$$
                   P_j=\prod_{i\le j}p_i,\qquad
                   Q_j=\operatorname{lcm}(1,\ldots,p_j).
$$

**Theorem 2.** Fix $c,g>0$. Take $U_j=P_j$ and $0<\alpha<1/3$, or $U_j=Q_j$ and $0<\alpha<1/4$. The number of full $\lfloor c j^\alpha\rfloor$ prefixes of $\lfloor gU_j\rfloor$ at $j\le Y$ is
$$
     \frac{Y^{1-\alpha}}{c(1-\alpha)\ln b}+O(Y^{1-\alpha-\kappa})
                       \quad\text{for some }\kappa>0.
\tag{11}
$$
For either sequence, the full prefix count at $j\le Y$ with target $\lfloor c(\ln j)^\gamma\rfloor$ or $\lfloor c(\ln p_j)^\gamma\rfloor$, any fixed $\gamma>0$, is asymptotic to $Y/(c(\ln Y)^\gamma\ln b)$. In particular, among prime arguments $p\le X$, the number with $\lfloor c(\ln p)^\gamma\rfloor$ prefixing $\prod_{q\le p,\ q\ {\rm prime}}q$ or $\operatorname{lcm}(1,\ldots,p)$, after multiplication by $g$ and flooring, is asymptotic to $X/(c(\ln X)^{\gamma+1}\ln b)$. All conclusions include $g=1$.

### Near-integer increments and exponential sums

Consider a block $J\le j<2J$, allowing any subinterval of the block. Write
$$
  Z_j=\log_b\!\left(\frac{gU_j}{c j^\alpha}\right),\qquad T_j=c j^\alpha
$$
for the power-target problem. For raw log discrepancy use $Z_j=\log_b(gU_j)$ and take $v=0$ below. For an integer frequency $u\ge1$, the increment of $uZ_j+vT_j$ is
$$
 u\log_b p_{j+1}+r_j,\qquad
 r_j=-u\alpha\log_b(1+1/j)+v c((j+1)^\alpha-j^\alpha),
\tag{12}
$$
except at transitions where a prime power of exponent at least 2 lies strictly between $p_j$ and $p_{j+1}$ for the lcm sequence. Every exact prime power multiplies the lcm by its underlying prime. The number of exceptional transitions in the block is at most $E=O(\sqrt{J\ln J})$, by counting prime powers up to $p_{2J+1}\asymp J\ln J$. Indeed there are $O(\sqrt{p_{2J+1}})$ possible squares and $O(p_{2J+1}^{1/3}\ln p_{2J+1})$ higher powers. Take $E=0$ for the primorial. In the raw log case $r_j=0$ at every ordinary transition.

Let $1\le u\le J^{1/3}$ and $|v|\le J^\tau$ with a fixed $0<\tau<1/2-\alpha$ for the power case. The expression on the right of (12), regarded as a sequence for all $j$ even at exceptional transitions, is increasing. Indeed,
$$
 |r_{j+1}-r_j|\ll u/J^2+|v|J^{\alpha-2}=o(u/(J\ln J)),
$$
while the gap between consecutive primes gives $u(\log_b p_{j+2}-\log_b p_{j+1})\gg u/(J\ln J)$. Also $|r_j|\ll u/J+|v|J^{\alpha-1}=o(\sqrt{u/J})$ uniformly in those frequencies.

Take $\eta=\sqrt{(u+E+1)/J}$, which tends to zero in this range. An ordinary increment within distance $\eta$ of an integer has $u\log_b p_{j+1}$ within $O(\eta)$ of an integer. This confines the prime to $O(u+1)$ intervals, each of length $O(J\ln J\,\eta/u)$ at scale $J\ln J$. They may be enlarged to that length at the endpoints of the prime range. The length bound is a positive power of $J$ or larger, since $\eta\ge\sqrt{u/J}$ and $u\le J^{1/3}$. The Brun–Titchmarsh upper bound for primes in an interval of length $y$ is $O(y/\ln y)$, so altogether there are $O(J\eta)$ such increments. [Montgomery and Vaughan, *The large sieve*](https://personal.science.psu.edu/rcv4/personal/Publications/large_sieve.pdf)

The remaining increments break into $O(u+E+1)$ consecutive pieces, by monotonicity and by cutting at the exceptional transitions. On each piece the increments lie monotonically in $[m+\eta,m+1-\eta]$ for one integer $m$. The first-difference bound on the corresponding exponential sum is $O(\eta^{-1})$. For completeness, write each term as $(\mathrm e(L_{j+1})-\mathrm e(L_j))/(\mathrm e(L_{j+1}-L_j)-1)$ with $L_j=uZ_j+vT_j$ and sum by parts. The reciprocal factor has size and total variation $O(\eta^{-1})$ on this arc, from its cotangent expression. Discarding the exceptional and near-integer increments at unit cost per term gives
$$
\left|\sum_{j\in I}\mathrm e(uZ_j+vT_j)\right|
  \ll J\eta+(u+E+1)/\eta
  \ll \sqrt{J(u+E+1)}
\tag{13}
$$
on every subinterval $I\subseteq[J,2J)$. Negative $u$ follow by conjugation and replacing $v$ by $-v$.

For the raw phases this gives interval discrepancy, in number of ranks, of
$$
 \begin{cases}
 O(J^{2/3}),&U_j=P_j,\\
 O(J^{3/4}(\ln J)^{5/4}),&U_j=Q_j .
 \end{cases}
\tag{14}
$$
Use Erdős–Turán with cutoff $H=\lfloor J^{1/3}\rfloor$, since $\sum_{u\le H}u^{-1}\sqrt{J u}\ll\sqrt{JH}$ and the extra term from $E$ is $O(\sqrt{JE}\ln J)$. The bound is uniform over arcs and rank subintervals. For either logarithmic target there are $O(1+(\ln J)^\gamma)$ constant-target rank intervals in such a block, since the target is monotone and $p_j\asymp j\ln j$. When the positive target is $a$, the arc of the raw log phase in (1) has length $\log_b(1+1/a)$. All relevant suffixes at late ranks are positive. Apply (14) to each constant-target interval and sum geometric blocks. For either logarithmic target $A(j)$, with the sum starting at the first positive target, the main term is
$$
 \sum_{j\le Y}\log_b(1+1/A(j))\sim\frac{Y}{c(\ln Y)^\gamma\ln b}
$$
The prime-argument formulation follows on taking $Y=\pi(X)\sim X/\ln X$.

### The moving floor for power targets

Put $q_j=\{T_j\}$ and $w_j=(c\ln b\,j^\alpha)^{-1}$. At late ranks the literal arc for $Z_j\bmod1$ has endpoints
$$
          \log_b(1-q_j/T_j),\qquad \log_b(1+(1-q_j)/T_j).
$$
They equal $w_j(-q_j,1-q_j)$ coordinate by coordinate, up to $O(w_jJ^{-\alpha})$ on the block. We estimate the count by allowing a small change in both endpoints and in $w_j$. Subdivide the ranks into $O(B)$ intervals of length $O(J/B)$ with $B=\lfloor J^\varepsilon\rfloor$ for sufficiently small fixed $\varepsilon>0$. On each interval choose $w_*$ with $w_j=w_*(1+O(B^{-1}))$. Take a smooth nonnegative partition of unity on the $q$-circle with $O(B)$ pieces of support $O(1/B)$. One can get these by translating a scaled smooth bump and normalizing by the sum of the translates. Each piece has Fourier absolute sum $O(1)$ and a tail above $K\ge B$ of $O_A((K/B)^{-A})$ for every $A>0$.

For pieces away from $q=0\bmod1$, bracket the literal arc by keeping a constant $q$ from that piece and moving both endpoints inward or outward by $O(w_*/B)$. The $O(1)$ pieces at $q=0\bmod1$ are bounded below by zero and above by an arc of length $O(w_*)$ around zero. Smooth each interval in $Z$ with a nonnegative kernel of support radius $w_*/B$, enlarging the upper interval and shrinking the lower interval beforehand by twice that radius. These bounds retain the half-open test. The mean on each good piece is $w_*+O(w_*/B)$. At nonzero $u$, its Fourier coefficients are
$$
         O_A\big(\min(w_*,|u|^{-1})(1+|u|w_*/B)^{-A}\big).
$$
The same estimate holds for the enlarged arc at the seam. Truncate both series at $H=\lfloor J^{1/3}\rfloor$ and $K=\lfloor J^\tau\rfloor$, respectively. The omitted terms are $O(J^{-A})$ for any chosen $A$ by using a sufficiently high Fourier decay estimate, as both $H w_*/B$ and $K/B$ grow as powers. These choices require $\varepsilon<\min(1/3-\alpha,\tau,\alpha)$.

Keep the $u=0$ contribution exactly, averaging only the $Z$-phase. At all other frequencies (13), together with the bound $O(1/|u|)$ and the absolute sum in $v$, gives the error in (14) per piece and rank interval, up to the negligible tails. The seam pieces affect the $u=0$ contribution only for $\|T_j\|\ll1/B$. There are $O(J/B+J^\alpha)$ such ranks, by monotonicity and $T_j'\asymp J^{\alpha-1}$ for the smooth real function $c j^\alpha$. Thus the block count is $\sum_j w_j$ with error at most
$$
 O\!\left(J^{1-\alpha}/B+1+B^2\left(J^{2/3}+\sqrt{JE}\ln J\right)\right).
$$
Choose $2\varepsilon<1/3-\alpha$ for $P_j$ and $2\varepsilon<1/4-\alpha$ for $Q_j$. Each error then saves a power over $J^{1-\alpha}$. The estimates hold for partial blocks, so geometric summation and the integral of $j^{-\alpha}$ give (11).

Massé and Schneider obtained Benford distribution of primorials with normalized discrepancy $O((\ln\ln J)^{1/2}/(\ln J)^{1/9})$. The prime interval upper bound above gives a power-saving discrepancy and the mixed frequencies for the changing target, with explicit allowances for the lcm's higher prime powers. The exponent endpoints in (11), full index words, and the gap-weighted count over all integer arguments of the physical primorial or lcm are left undetermined. [Massé and Schneider, Theorem 3.4](https://www.impan.pl/shop/en/publication/transaction/download/product/82868)

## Exact finite checks

The 432 cell tests used $b\in\{2,3,10\}$, $a=b^i-1,b^i,b^i+1$ for $1\le i\le4$, and $k\in\{0,1,3\}$. Taking $gU$ at both endpoints and one half below each endpoint, the tests compared (1) with the digit strings of the floored values. In a full period modulo $2^3 3^2 5^2 7=12{,}600$, enumeration of the capped valuations at $2,3,5,7$ agreed with the product probabilities for all 72 profiles.

For the arithmetic scans through 200,000, start the totient value at $n$ and, for each prime $p\mid n$, subtract $1/p$ of its current value. Sum each divisor into all its multiples to compute $\sigma$. Direct coprimality and divisor checks verified both sieves through 128. The logarithmic target thresholds were certified by enclosing correctly rounded decimal logarithms using adjacent decimals and rounding the squaring bounds outward for exponent 2. At each positive target $a$, choose the largest radix power $b^k$ with $a b^k\le U_n$, if any, then apply the strict upper edge of (1). Here are the counts at $c=g=1$. [Python decimal arithmetic](https://docs.python.org/3/library/decimal.html)

| Base | Target exponent $\alpha$ | $\varphi$ hits through 200,000 | $\sigma$ hits through 200,000 |
| ---: | ---: | ---: | ---: |
| 2 | 1 | 23,238 | 25,812 |
| 2 | 2 | 2,411 | 2,396 |
| 10 | 1 | 7,699 | 8,089 |
| 10 | 2 | 657 | 924 |

The same computation checks the radical factorization for every index in the range and tests the literal base-two and base-three cells. There are 18 binary totient-prefix hits, namely 1 and the powers of two. The 85 ternary ones are 1 and the integers with radical 6. The full binary index prefixes of $\sigma(n)$ occur at $1,6,28,496,8128,30240,32760$ through 200,000.

The prime-rank scan goes through $j=3000$, with $p_{3000}=27{,}449$. Each prime multiplies the primorial, and each prime power multiplies the lcm by its underlying prime. An independent succession of pairwise lcms verified the lcm values through rank 200. For a rational power target $a=\lfloor j^{r/s}\rfloor$, compare integer powers $a^s\le j^r<(a+1)^s$. The decimal counts at $c=g=1$ are as follows.

| Target | Primorial hits | Lcm hits |
| --- | ---: | ---: |
| $\lfloor\ln j\rfloor$ | 213 | 200 |
| $\lfloor\ln p_j\rfloor$ | 135 | 163 |
| $\lfloor j^{1/5}\rfloor$ | 314 | 318 |
| $\lfloor j^{3/10}\rfloor$ | 180 | 167 |

The last lcm count is finite evidence beyond the analytic range in (11).
