# When a digit product is a full prefix of a power

Write $\ell_b(n)$ for the length of the ordinary base-$b$ word of a positive integer $n$. The ordinary digit product is positive precisely when all digits lie in $A=\{1,\ldots,b-1\}$. For the product of nonzero digits use $A=\{0,\ldots,b-1\}$, with weight $w(a)=\max(1,a)$ for every digit. In both cases let $P_A(n)$ be the product of the digit weights for inputs whose digits lie in $A$. For $g>0$ and a fixed real $d\ge1$, let $H_L(g,d;A)$ count such inputs of length $L$ for which the full word of $P_A(n)$ is a prefix of the word of $\lfloor gn^d\rfloor$. A zero output gives no hit. The two decimal product functions are recorded in the OEIS. [OEIS A007954](https://raw.githubusercontent.com/oeis/oeisdata/main/seq/A007/A007954.seq), [OEIS A051801](https://raw.githubusercontent.com/oeis/oeisdata/main/seq/A051/A051801.seq)

## Three growth rates

Fix an integer base $b\ge3$ and put
$$
 Z_A(s)=\sum_{a\in A}w(a)^{-s},\qquad
 U(s)=\sum_{a=1}^{b-1}a^{-s},\qquad
 \mu=\frac1b\sum_{a=0}^{b-1}\ln w(a).
$$

For each alphabet let $\lambda_+=Z_A(s_+)=b^{s_+}$, with $s_+>0$. For the full alphabet $A=\{0,\ldots,b-1\}$ let $\lambda_{\mathrm{typ}}=Z_A(s_{\mathrm{typ}})$, where $\ln Z_A(s_{\mathrm{typ}})=s_{\mathrm{typ}}(\ln b-\mu)$. Each equation has a unique positive root since $Z_A$ decreases and the corresponding right side in exponential form increases. The growth base for a fixed multiplier is $\limsup_{L\to\infty}(1+H_L(g,d;A))^{1/L}$. For almost every multiplier the limit exists.

| Scope | Ordinary product | Product of nonzero digits |
| --- | --- | --- |
| Average over a log-multiplier interval | $U(1)$ | $1+U(1)$ |
| Lebesgue-almost every fixed multiplier | $1$ | $\lambda_{\mathrm{typ}}$ |
| Largest limsup over fixed multipliers | $\lambda_+$ for the zero-free alphabet | $\lambda_+$ for the full alphabet |

For every fixed real $d\ge1$, each harmonic average $Z_A(1)$ lies strictly between the corresponding almost-everywhere and maximal growth bases. The maximal rate occurs on a residual set of multipliers for each alphabet.

In base two the ordinary convention admits only the all-one word at each length, and the product of nonzero digits is one for every positive integer. Every positive binary word starts with one. For every fixed $g>0,d\ge1$ and all sufficiently large $L$, the two counts are therefore $1$ and $2^{L-1}$.

## Inverse prefix intervals

Let $m=P_A(n)>0$. Its word prefixes the integer output exactly when

$$
 m b^k\le gn^d<(m+1)b^k\qquad(k\in\mathbb Z_{\ge0}),
 \tag{1}
$$

because both endpoints are integers. They remain lower-inclusive and upper-exclusive when the output is floored. Write $t=\ell_b(m)$, $x=n/b^L$, $\xi_L=\{dL\}$ and $j=k-\lfloor dL\rfloor+t$. The normalized interval for fixed $m,L,j$ is

$$
 I_{m,L,j}(g)=\left[
 \left(\frac{m b^{j-t-\xi_L}}g\right)^{1/d},
 \left(\frac{(m+1)b^{j-t-\xi_L}}g\right)^{1/d}
 \right).
 \tag{2}
$$

Intersect (2) with $[1/b,1)$ and require $k\ge0$. On a compact interval of positive multipliers there are only boundedly many integers $j$ to consider, since $m b^{-t}\in[1/b,1)$ and $(m+1)b^{-t}\le1$. For each such $j$, the width in (2) is $O(b^{-t})$. A depth-$T$ digit interval in the normalized coordinate is $[v b^{-T},(v+1)b^{-T})$ for a length-$T$ integer word $v$. At most a bounded number of depth-$t$ digit intervals meet (2). Also, for a fixed depth-$T$ digit interval $[x_-,x_+)$ within $[1/b,1)$, the multipliers for which it meets (2) lie between $m b^{j-t-\xi_L}/x_+^d$ and $(m+1)b^{j-t-\xi_L}/x_-^d$. The difference is $O(b^{-T}+b^{-t})$. All these bounds are uniform on the chosen compact multiplier interval.

For an admitted length-$L$ input, $m\le(b-1)^L$ and $t\le L$. All prime factors of $m$ lie in $\mathcal P=\{p:p<b,\ p\text{ prime}\}$. Bounding each valuation separately gives $O_b((L+1)^{\#\mathcal P})$ possible products. Write $\boldsymbol v(a)$ for the vector of valuations of $w(a)$ at these primes.

## Counting completions

An admitted prefix of length $T\le L$ with product $u$ requires the remaining word to have product $m/u$. A nonintegral ratio gives no completions. For an integral ratio, the number of suffix words of the required product is at most
$$
 (m/u)^s Z_A(s)^{L-T}\qquad(s\ge0).
 \tag{3}
$$

Giving each letter weight $w(a)^{-s}$ makes every counted suffix have weight $(m/u)^{-s}$. With $T=t$ and $s=s_+$, use $m<b^t$ to bound (3) by $\lambda_+^L u^{-s_+}$. Summing over products and the bounded number of relevant depth-$t$ digit intervals gives $H_L\ll (L+1)^{\#\mathcal P}\lambda_+^L$, uniformly on compact intervals of positive multipliers for fixed $b,d$.

For the lower bounds, take a positive probability vector $\boldsymbol p=(p_a)_{a\in A}$ with valuation mean $\boldsymbol m(\boldsymbol p)=\sum_a p_a\boldsymbol v(a)$. Suppose a suffix of length $R$ requires an integer valuation vector $R\boldsymbol m(\boldsymbol p)+O(E)$, where $E=o(R)$. Start with $\lfloor Rp_a\rfloor$ occurrences of digit $a$. The digit $p$ changes only the coordinate for the prime $p$, by one per occurrence. Correct each coordinate exactly by adjusting the count of its prime digit, then adjust digit one to restore the length. The corrections are $O(E+1)$ and all counts are nonnegative for large $R$ because each $p_a>0$. All permutations of the adjusted counts have the required product. Their number has logarithm

$$
 R\mathcal H(\boldsymbol p)+O(E+\ln(R+1)),\qquad
 \mathcal H(\boldsymbol p)=-\sum_{a\in A}p_a\ln p_a.
 \tag{4}
$$

This follows from Stirling's formula and differentiability of the entropy at the positive vector $\boldsymbol p$.

## Averaging over multipliers

For each compact interval of positive multipliers, $gn^d\ge P_A(n)$ for every admitted $n$ at sufficiently large $L$. Indeed, a leading digit $a$ gives $n\ge a b^{L-1}$ and $P_A(n)\le a(b-1)^{L-1}$. Thus the circle form of (1) is exact there. In $u=\log_b g$, the hit at a given $n$ is a one-periodic half-open arc with left endpoint $\theta_n=\log_b m-d\log_b n\bmod 1$ and length $\log_b(1+1/m)$. Averaging over one period gives the sum of these lengths. Since the first digit is positive in both alphabets,

$$
 \sum_{n\ {\rm admitted},\,\ell_b(n)=L}P_A(n)^{-s}=U(s)Z_A(s)^{L-1}
$$

so the mean is $U(1)Z_A(1)^{L-1}/\ln b+O_b(Z_A(2)^{L-1})$ by expanding the arc length.

More generally, for every fixed bounded log-multiplier interval $J$ of positive length,

$$
 \int_J H_L(b^u,d;A)\,du
 \sim |J|\frac{U(1)}{\ln b} Z_A(1)^{L-1}.
 \tag{5}
$$

For a fixed nonzero integer Fourier mode $h$, a hit arc contributes $e^{-2\pi i h\theta_n}(1/(m\ln b)+O_{b,h}(m^{-2}))$ to the integral against $e^{-2\pi i h u}$. The summed error is exponentially smaller than $Z_A(1)^L$, since $Z_A(2)<Z_A(1)$. In the main term, normalize the weights $m^{-1}$ by $U(1)Z_A(1)^{L-1}$. The digits after the first are then independent with probabilities proportional to $w(a)^{-1}$. Approximate $\log_b(n/b^L)$ by truncating $n/b^L$ to its first $\lfloor L/2\rfloor$ digits. The error is $O_b(b^{-\lfloor L/2\rfloor})$ because $n/b^L\in[1/b,1)$. Conditional on these digits, the remaining contribution of $\log_b m$ is a power of

$$
 Z_A(1)^{-1}\sum_{a\in A} w(a)^{-1}\exp(-2\pi i h\log_b w(a)).
$$

Its modulus is less than one because the digit one has phase zero and some prime digit has irrational logarithm to base $b$. In base three take 2. For $b\ge4$, unique factorization precludes both $\log_b 2$ and $\log_b 3$ being rational. Hence the fixed nonzero Fourier coefficients of the measures $H_L(b^u,d;A)\,du/(U(1)Z_A(1)^{L-1})$ on the circle tend to zero, and their total masses tend to $1/\ln b$. Trigonometric polynomial approximation gives weak convergence to $du/\ln b$. Interval endpoints have zero limiting mass. Splitting $J$ into intervals of length at most one proves (5).

For a fixed positive integer word $B$, the fraction of admitted length-$L$ inputs whose digit product begins with $B$ tends to $\log_b(1+1/B)$. With uniform input digits on the admitted alphabet after the first digit, the same characteristic function argument gives equidistribution of $\log_b P_A(n)\bmod1$. Inputs with $P_A(n)<B$ have only boundedly many digits of weight at least two and form a vanishing fraction. The fixed-word arc therefore gives the limit.

## Almost every fixed multiplier

For every fixed $d\ge1$ and almost every $g>0$, the ordinary product satisfies

$$
 H_L(g,d;A)\le \exp(O_{b,d,g}((\ln L)^2)).
 \tag{6}
$$

For the product of nonzero digits, almost every $g$ satisfies

$$
 \ln H_L(g,d;A)=L\ln\lambda_{\mathrm{typ}}
       +O_{b,d,g}(\sqrt{L\ln L}).
 \tag{7}
$$

These assertions concern all sufficiently large lengths. For (7) the count is positive there.

**Digit frequencies in the inverse intervals.** Fix a compact positive multiplier interval and a nonnegative integer $K$. For almost every multiplier in the interval, at every sufficiently large $L$ the following holds. For every product $m$ supported on $\mathcal P$ with $t=\ell_b(m)\le L$ and every relevant branch $j$ in (2), each digit interval of depth $T=t$ or $T=t+K$ meeting (2) has $T/b+O_b(\sqrt{T\ln L})$ occurrences of each digit in its defining word.

Among the $b^T$ words of depth $T$, including those with leading zero, the proportion with some digit count differing from $T/b$ by more than $\Gamma\sqrt{T\ln L}$ is at most $2b L^{-2\Gamma^2}$. For one digit, the count is a sum of independent Bernoulli variables under the uniform word law. The log moment generating function of a centered Bernoulli is bounded by $\theta^2/8$, by integrating its second derivative, a tilted variance at most $1/4$. Applying the exponential Markov inequality to deviations of either sign gives the bound $2L^{-2\Gamma^2}$. Sum over the $b$ digits. By the inverse interval estimates, each excluded word meets (2) on a multiplier set of length $O(b^{-t})$. The union for a product and branch has length $O(L^{-2\Gamma^2})$, since $b^{T-t}\le b^K$. Choose $2\Gamma^2>\#\mathcal P+2$ to make the sum over products, branches and $L$ finite. Borel–Cantelli proves the claim. Countably many compact intervals exhaust the positive multipliers.

For an ordinary hit the depth-$t$ prefix has no zeros, so $t/b=O_b(\sqrt{t\ln L})$ and $t=O_b(\ln L)$. The product is less than $b^t$, so there are at most $O_b(\ln L)$ digits of weight at least two. Choosing those positions and their digits gives at most $\exp(O_b((\ln L)^2))$ inputs for every sufficiently large $L$ at the multiplier in question. This proves (6).

For the product of nonzero digits, take $s=s_{\mathrm{typ}}$ and put $C=\ln b-\mu>0$. The digit frequencies give a prefix product with log $\mu t+O_b(\sqrt{t\ln L})$ at depth $t$. By (3) the log count from this prefix and product is at most

$$
 s(Ct+O_b(\sqrt{t\ln L}))+(L-t)\ln\lambda_{\mathrm{typ}}
 =L\ln\lambda_{\mathrm{typ}}+O_b(\sqrt{L\ln L}).
$$

The polynomially many choices give the same upper bound.

For the lower bound use $p_a=w(a)^{-s}/\lambda_{\mathrm{typ}}$ and write $\xi=\sum_a p_a\ln w(a)>0$, $\kappa=C/\xi$, and $\boldsymbol\mu=b^{-1}\sum_{a=0}^{b-1}\boldsymbol v(a)$. At each length $L$, put $h=\lfloor L/(1+\kappa)\rfloor$. Choose $m$ by rounding each component of $h\boldsymbol\mu+(L-h)\boldsymbol m(\boldsymbol p)$ down to an integer prime valuation. Since $(L-h)\xi=hC+O_b(1)$,
$$
 \ln m=h\mu+(L-h)\xi+O_b(1)=h\ln b+O_b(1).
$$
Thus $t=h+O_b(1)$ and $t/L$ tends to $1/(1+\kappa)<1$.

The left endpoint of some branch lies in $[1/b,1)$, since the allowed interval for $\log_b(m/g)+k-dL$ is $[-d,0)$, of length at least one. This branch has $k\ge0$ at large lengths because $t/L$ stays below one. For any such branch to reach the upper boundary $x=1$, its left endpoint must be within $O(b^{-t})$ of 1. By the smooth relation between that endpoint and $g$, the multipliers for which this happens belong to intervals of total length $O(b^{-t})$ on the fixed compact. This is summable over $L$. Borel–Cantelli gives an unclipped branch at every sufficiently large $L$ for almost every $g$. The width of this branch is bounded below by a positive constant times $b^{-t}$, since the left endpoint is at least $1/b$ and the relative increment in (2) is $(1+1/m)^{1/d}-1$. Choose $K$ fixed and large enough that a full depth-$t+K$ interval fits strictly inside it. Its digits satisfy the frequency estimate already proved.

The valuations of the selected prefix are $h\boldsymbol\mu+O_b(\sqrt{L\ln L})$. With $R=L-t-K$, the required suffix valuations are $R\boldsymbol m(\boldsymbol p)+O_b(\sqrt{L\ln L})$. Formula (4) gives completions for every large $L$. Since $\mathcal H(\boldsymbol p)=\ln\lambda_{\mathrm{typ}}+s\xi$ and $R\xi=Ch+O_b(1)$, using $sC=\ln\lambda_{\mathrm{typ}}$ gives log count $L\ln\lambda_{\mathrm{typ}}+O_b(\sqrt{L\ln L})$. This establishes (7) together with the upper bound. For the full alphabet Jensen's strict inequality gives $\ln Z_A(1)>\ln b-\mu$, so $s_{\mathrm{typ}}>1$. For both alphabets $Z_A(1)<b$, so $s_+<1$. These inequalities prove the asserted ordering of the growth bases.

## Ordinary counts at rational exponents

Suppose $d\ge1$ is rational with denominator $q$ in lowest terms. Outside a set of local Hausdorff dimension at most $\log_b(b-1)$, only finitely many products can occur among the ordinary hits at a fixed multiplier. Removing an additional countable set of multipliers gives an eventual polynomial in $L$ on each residue modulo $q$. Some polynomials can be identically zero.

The phase $\xi_L$ in (2) takes only $q$ values. For a product of length $t$, there are $(b-1)^t$ candidate depth-$t$ words with no zero. Each branch and word gives a multiplier interval of length $O(b^{-t})$. The number of products at each $t$ is polynomial in $t$, and the branches are bounded in number on compact multiplier intervals. For every dimension greater than $\log_b(b-1)$, the Hausdorff cover sum over $t$ converges. Outside the limsup only bounded product lengths occur, giving finitely many products.

For a fixed product $m$, an ordinary input has at most $\lfloor\log_2 m\rfloor$ digits different from one. Append an infinite tail of ones to the normalized input. Its value moves by $b^{-L}/(b-1)$ into the set of infinite zero-free words with at most $\lfloor\log_2 m\rfloor$ digits different from one. This set is countable and compact. Any sequence of its words has a digitwise convergent subsequence and the same bound holds for the limit. Their normalized values lie in $(1/b,1)$ since $b\ge3$. For each $m,j$ and residue, each endpoint in (2) coincides with a particular value in this set at at most one multiplier. Excluding all such coincidences removes only countably many multipliers.

At a remaining multiplier, the finitely many relevant endpoints for each product and residue are separated from the compact set by a positive distance. The suffix exponents are eventually nonnegative for every relevant branch since $m$ is fixed. Choose a fixed depth $T$ such that every depth-$T$ interval containing a point of the compact set is disjoint from all those boundaries. For $L\ge T$ the original normalized input and its extension by ones share the first $T$ digits. On the residue in question, acceptance is therefore decided by this fixed prefix. If an accepted length-$T$ prefix leaves residual product $v$, the possible multiplicities $c_a$ of digits $a\ge2$ in a completion are the finitely many solutions of $\prod_{a=2}^{b-1}a^{c_a}=v$. The count for each choice is $(L-T)_{\sum_{a\ge2}c_a}/\prod_{a\ge2}c_a!$, where the numerator is a falling factorial. All other digits are ones. This is polynomial for large $L$, and summation over products and prefixes yields the stated eventual polynomial on each residue.

## Multipliers attaining the maximal rate

For every fixed $d\ge1$ and either alphabet, the set of $g$ with limsup growth base $\lambda_+$ is residual in $(0,\infty)$. Its local Hausdorff dimension is zero for the ordinary product and at most $\log_b 2$ for the product of nonzero digits.

Take $s=s_+$, $p_a=w(a)^{-s}/\lambda_+$, $\xi=\sum_a p_a\ln w(a)$ and $\kappa=\ln b/\xi$. Choose a prime digit $p_0$ with irrational $\log_b p_0$, as in the proof of (5). For each positive integer $N$ and integer $0\le u\le\lfloor\sqrt N\rfloor$, choose the product with valuation vector

$$
 \boldsymbol\nu(m)=\lfloor N\kappa\boldsymbol m(\boldsymbol p)\rfloor+u\boldsymbol e_{p_0},
 \qquad L=\lfloor(1+\kappa)N\rfloor .
$$

Here $\boldsymbol\nu(m)$ lists the prime valuations of $m$, the floor acts coordinatewise and $\boldsymbol e_{p_0}$ is the unit vector for $p_0$. Thus $\ln m=N\ln b+O_b(\sqrt N)$ and $t=N+O_b(\sqrt N)$. At depth $T=t+K$ choose the all-one prefix, whose digit interval contains $x_0=1/(b-1)$ and has width $b^{-T}$. Write $x_-,x_+$ for its endpoints. Since $m b^{-T}\le b^{-K}$, a large fixed $K$ gives $(x_+/x_-)^d<1+1/m$. The interval
$$
 \left(\frac{m b^{k-dL}}{x_-^d},\frac{(m+1)b^{k-dL}}{x_+^d}\right)
$$
of multipliers is then nonempty and places the whole closed digit interval strictly in (2). In log coordinate its endpoints are within $O(b^{-t})$ of $\log_b(m b^{k-dL}/x_0^d)$. On any compact interval of positive multipliers the relevant integers $k$ are nonnegative for large $N$, since $dL-t\to\infty$.

The all-one prefix has product one. The suffix of length $R=L-T$ must have valuation vector $R\boldsymbol m(\boldsymbol p)+O_b(\sqrt N)$. Equation (4) gives log count $L\ln\lambda_++O_b(\sqrt N)$, since $\mathcal H(\boldsymbol p)=\ln\lambda_++s_+\xi$, $R=\kappa N+O_b(\sqrt N)$ and $s_+\kappa\xi=\ln\lambda_+$. For each $N$, the phases of $\log_b(m b^{k-dL}/x_0^d)$ modulo one are a translate of the first $1+\lfloor\sqrt N\rfloor$ points of the irrational rotation by $\log_b p_0$. Their maximal gap tends to zero. Shifting by $k$ and using the $O(b^{-t})$ errors shows that every open multiplier interval contains one of the constructed open intervals for arbitrarily large $N$. The intersection of the open dense tail unions is a dense $G_\delta$. Every multiplier there attains $\lambda_+$ by the lower count and (3).

For the dimension bound, restrict to a compact multiplier interval. Along a sequence of blocks realizing the maximal limsup, one product and one depth-$t$ digit interval must give log count $(\ln\lambda_++o(1))L$, since the number of groups is polynomial in $L$. On these blocks $t\ge cL$ for some $c>0$. Indeed for fixed $s'>s_+$, the bound $b^{s't}Z_A(s')^{L-t}$ from (3) has rate strictly below $\ln\lambda_+$ for sufficiently small $t/L$. At $s_+$ the bound $\lambda_+^L u^{-s_+}$ shows that the prefix product $u$ has log $o(L)=o(t)$. Thus only $o(t)$ prefix digits have weight at least two.

Let $q_0$ be the number of digits of weight one. For $0<\epsilon<1/2$, the number of depth-$t$ words with at most $\epsilon t$ digits of weight at least two is bounded above by
$$
 \sum_{0\le r\le\epsilon t}\binom tr (b-q_0)^r q_0^{t-r}
 \le (t+1)\exp\big((\ln q_0+h(\epsilon)+\epsilon\ln b)t\big),
$$
where $h(\epsilon)=-\epsilon\ln\epsilon-(1-\epsilon)\ln(1-\epsilon)$ is the binary entropy. For each such word there are polynomially many products and $O(t)$ possible $L$, since $cL\le t\le L$. Each branch gives a multiplier interval of length $O(b^{-t})$. The Hausdorff cover sum and $\epsilon\to0$ give dimension at most $\log_b q_0$. In the ordinary case $q_0=1$, and the residual set meets every open interval, so the local dimension is zero. For the product of nonzero digits $q_0=2$.

For a cumulative count through $X$, the corresponding index exponent is the logarithm of the per-digit growth base divided by $\ln b$. To pass from length blocks to a limsup, sum all blocks for the upper bound and use cutoffs at completed blocks for the lower bound. Under (7) the last completed block already gives the lower bound at every large cutoff.

## Exact unscaled counts

Take $g=d=1$. Let $c_R(v)$ count words of length $R\ge0$ over $A$ with product $v>0$. Such words are suffixes, so they can start with zero when $0\in A$. Starting with $c_0(1)=1$ and $c_0(v)=0$ for $v\ne1$, append a digit to obtain

$$
 c_{R+1}(v)=\sum_{\substack{a\in A\\ w(a)\mid v}}c_R(v/w(a)).
$$

For each target product $m$, its word prescribes the first $\ell_b(m)$ digits of $n$. Its digits must lie in $A$ and its own product $P_A(m)$ must divide $m$. Therefore

$$
 H_L(1,1;A)=
 \sum_{\substack{m\ \mathrm{supported\ on}\ \mathcal P\\ m\le(b-1)^L,\ \ell_b(m)\le L\\
              \text{the word of }m\text{ is admitted},\ P_A(m)\mid m}}
 c_{L-\ell_b(m)}\big(m/P_A(m)\big).
 \tag{8}
$$

Every $m$ supported on $\mathcal P$ whose word passes these digit and divisibility tests occurs in some hit. Concatenate its word with the prime digits of $m/P_A(m)$, repeated according to their valuations. Further ones can be appended at any length. The recursion gives a polynomial-time exact count in $L$ for fixed $b$, since the valuation vectors have polynomially many states and the counts have $O_b(L)$ bits. The divisibility test on the product word is the one studied by He and Sanna in the ordinary convention and by Sanna for the product of nonzero digits. [He and Sanna, *Counting numbers that are divisible by the product of their digits*](https://arxiv.org/abs/2403.14812), [Sanna, *On numbers divisible by the product of their nonzero base b digits*](https://arxiv.org/abs/1809.05463)

The ordinary decimal identity sequence is Eric Angelini and Carole Dubois's A352463 (2022). For example $126$ starts with its digit product $12$. Appending a one preserves any hit of the identity in either convention and any radix, recovering the decimal observation credited to Robert Israel in the record. [OEIS A352463](https://raw.githubusercontent.com/oeis/oeisdata/main/seq/A352/A352463.seq)

### Ternary products and Sloane's conjecture

In base three every product is $m=2^s$, where $s$ counts the twos of the input. Let $t_s=\ell_3(2^s)$ and let $\omega_s$ count the twos of the product word. In the ordinary case admit only the powers of two with no ternary zero. In the nonzero-product case all powers are admitted. In either case $\omega_s\le s$ since $t_s\le s$ for $s\ge1$, and $s=0$ has $\omega_0=0$. Put $q_0=1$ or $2$ for the respective number of neutral suffix digits. Formula (8) becomes

$$
 H_L(1,1;A)=
 \sum_{\substack{s\ {\rm admitted}\\t_s\le L,\ 0\le s-\omega_s\le L-t_s}}
 \binom{L-t_s}{s-\omega_s}q_0^{L-t_s-(s-\omega_s)}.
 \tag{9}
$$

Robert I. Saye verified Sloane's zeroless-power conjecture through exponent $2\cdot3^{45}$. In that range the ordinary convention admits exactly $s=0,1,2,3,4,15$. Their pairs $(t_s,s-\omega_s)$ are $(1,0),(1,0),(2,2),(2,1),(3,3),(10,9)$. A length-$L$ input can have at most $L$ twos. Thus for every $1\le L\le2\cdot3^{45}$ the ordinary count is

$$
 2+\binom{L-2}{1}+\binom{L-2}{2}+\binom{L-3}{3}+\binom{L-10}{9},
 \tag{10}
$$

Here an out-of-range binomial coefficient is zero. Validity of (10) for every $L$ is equivalent to Sloane's conjecture because any further zeroless power would add a positive count at some length. The zeroless exponents and their ternary words are listed separately in the OEIS. Saye also treats Erdős's conjecture about powers whose expansions omit the digit two. [Saye, *On Two Conjectures Concerning the Ternary Digits of Powers of Two*, §4](https://cs.uwaterloo.ca/journals/JIS/VOL25/Saye/saye3.pdf), [OEIS A102483](https://raw.githubusercontent.com/oeis/oeisdata/main/seq/A102/A102483.seq), [OEIS A346497](https://raw.githubusercontent.com/oeis/oeisdata/main/seq/A346/A346497.seq)

The exponent of (9) can be stated in terms of the admitted powers. If their set is finite, its limsup growth base is $q_0$, by the finite sum. If their set is infinite, put $c=\log_3 2$ and

$$
 \delta=\limsup_{\substack{s\to\infty\\s\ {\rm admitted}}}(1-\omega_s/s).
$$

Then $\delta\in[1-c,1]$, and the length-block limsup growth base is the unique $\lambda>q_0$ solving

$$
 \lambda=q_0+\lambda^{-c/\delta}.
 \tag{11}
$$

For an upper bound replace $\delta$ in (11) by $\delta'>\delta$, and use the resulting root $\lambda'$ to assign probability $(\lambda')^{-1}$ to each weight-one digit and $(\lambda')^{-1-c/\delta'}$ to digit two. Every admissible suffix of length $R=L-t_s$ and weight $s-\omega_s$ twos has probability $(\lambda')^{-R-(c/\delta')(s-\omega_s)}\gg(\lambda')^{-L}$ for large $s$, since $t_s=cs+O(1)$ and $s-\omega_s\le\delta' s$. Sum over the $O(L)$ choices of $s$. Bounded exponents give at most a polynomial times $q_0^L$. Letting $\delta'\downarrow\delta$ proves the upper bound. For the lower bound take a subsequence with $(s-\omega_s)/s\to\delta$ and use the root $\lambda$ from (11). Set $p=\lambda^{-1-c/\delta}$ and choose $R$ nearest to $(s-\omega_s)/p$. Use exactly $s-\omega_s$ twos and split the other digits as equally as possible among the $q_0$ weight-one digits. The log count of these words is $R(1+cp/\delta)\ln\lambda+o(R)$ by Stirling, and $L=R+t_s=(1+cp/\delta+o(1))R$. This proves the lower bound.

In particular, the ordinary unscaled index exponent is zero in base three if and only if there are finitely many zeroless powers of two. Otherwise the limsup growth base is at least $3/2$, the root at $\delta=1-c$ with $q_0=1$. For the product of nonzero digits, (11) depends on the count of twos throughout the ternary expansions of the powers of two at this fixed multiplier. Whole-word digit statistics for smooth integers also arise in the persistence problem. [De Faria and Tresser, *On Sloane's persistence problem*](https://arxiv.org/abs/1307.1188)

### An unconditional strict upper bound in base four

In the ordinary convention any product word divisible by $b$ ends in zero, so a hit in (8) has $b\nmid m$. Thus some prime $p\mid b$ has $v_p(m)<v_p(b)$, and the input contains at most $v_p(b)-1$ digits divisible by $p$. For each prime $p\mid b$ put $Z_p(s)=\sum_{1\le a<b,\ p\nmid a}a^{-s}$ and let $s_p\ge0$ solve $\ln Z_p(s_p)=s_p\ln b$. If the sum has only the digit one, $s_p=0$. When taking the weighted sum in (3), choose the positions of the at most $v_p(b)-1$ exceptional suffix digits. Their weighted sum and the loss of that many factors $Z_p(s_p)$ cost at most a constant times a polynomial in $L$. The other digits give the restricted weight sum. Since $m<b^t$, (3) at $s_p$ then bounds the group by a polynomial times $b^{s_p L}$. Summation over products and $p$ gives the upper growth base $\max_{p\mid b}b^{s_p}$.

For $b=4$ the upper base satisfies $\lambda=1+\lambda^{-\log_4 3}$ and is strictly below the harmonic base $U(1)=11/6$, since $\log_4 3>1/2$ and $1+(11/6)^{-1/2}<11/6$. The possible products are $3^s$ and $2\cdot3^s$. For $s\ge2$, $3^s$ is $1$ or $3$ modulo eight, so its digit in the fours place is even. An odd product requires every prefix digit to be odd, leaving only the products $1$ and $3$ in this family. For $2\cdot3^s$, its units digit two consumes the only factor of two, so all higher digits must be odd. These higher digits give the base-four word of $(3^s-1)/2$. For $s\ge2$, oddness of its units digit requires $3^s\equiv3\bmod4$, hence $s$ odd. For $s\ge3$ the digit in its fours place must also be odd, which for odd $s$ requires $3^s\equiv11\bmod16$ and hence $s\equiv3\bmod4$. The remaining exponents still require the digit test of (8).

## Exact counts and numerical bounds

The length counts below use (8), with the product of each free suffix accumulated from the recursion for $c_R$. Direct digit enumeration and the integer cells were compared on 105,598 unscaled cases in bases 2 through 10 and 23,500 scaled cases with rational exponents or multipliers. Four additional probes check the half-open endpoints. The decimal enumeration reproduces the first 60 hits of A352463 through 11,287, and direct ternary arithmetic reproduces the six zeroless powers through exponent 5000. Formula (10) uses Saye's larger finite verification.

| $b$ | $L$ | Ordinary | Nonzero product |
| ---: | ---: | ---: | ---: |
| 3 | 12 | 141 | 27,776 |
| 3 | 60 | 2,505,464,673 | 325,371,326,820,874,518,209,185 |
| 4 | 36 | 565 | 21,196,427,266,968,829 |
| 5 | 20 | 1,250,289 | 1,959,784,648 |
| 8 | 20 | 12,277 | 144,219,589,042 |
| 10 | 12 | 46,960 | 4,901,342 |
| 10 | 28 | 113,256,759,769 | 29,111,685,770,834,533 |

The endpoint decimals below are exact rational bounds for the three roots. In base ten the ordinary harmonic base is $7129/2520$ and the harmonic base for the product of nonzero digits is $9649/2520$.

| $b$ | Nonzero product, almost everywhere | Ordinary, largest limsup | Nonzero product, largest limsup |
| ---: | --- | --- | --- |
| 3 | $(2.48346,2.48347)$ | $(1.71225,1.71226)$ | $(2.55350,2.55351)$ |
| 4 | $(2.77358,2.77359)$ | $(2.20709,2.20710)$ | $(2.99671,2.99672)$ |
| 10 | $(3.40666,3.40667)$ | $(4.12802,4.12803)$ | $(4.83424,4.83425)$ |

To certify a bracket, put $C=\ln b-\mu$ for the almost-everywhere root or $C=\ln b$ for the maximal root, and compare $\lambda$ with $\sum_{a\in A}\exp(-(\ln\lambda)(\ln w(a))/C)$ at both rational endpoints. The sum decreases with $\lambda$. For rational logarithm bounds, reduce the argument to $1\le x\le2$ by powers of two. At $r=(x-1)/(x+1)$, the first 14 terms of $2\sum_{i\ge0}r^{2i+1}/(2i+1)$ give a lower bound, with tail at most $2r^{29}/(29(1-r^2))$. This also bounds $\ln2$. For $0\le v<34$, sum the series of $e^v$ through degree 32 and bound the tail by $v^{33}/(33!(1-v/34))$. Applying these rational bounds to the logarithms and taking reciprocals of the positive exponential bounds gives the two strict endpoint comparisons in each bracket.

## Lean formalization of the finite core

The exact radix-cell statements and the ternary completion identity are formalized in the standalone [`DigitProduct` library](../lean/DigitProduct.lean). [`DigitProduct/Cells.lean`](../lean/DigitProduct/Cells.lean) defines the ordinary product, the product of nonzero digits, and the zero-free input predicate. Its `prefix_cell_iff` theorem specializes the integer prefix-cell criterion, `decimal_product_prefix_iff` gives the decimal ordinary-product form, `decimal_product_cell_unique` proves uniqueness of the suffix length, and `binary_nonzero_product_prefix` together with `binary_nonzero_product_cell` handles the binary nonzero-product convention.

[`DigitProduct/Ternary.lean`](../lean/DigitProduct/Ternary.lean) defines the ternary power word, its length and number of twos, explicit binary and ternary suffix-word enumerators, and a standard-library binomial coefficient. The theorems `binary_suffix_count` and `ternary_suffix_count` prove the two completion counts. `ordinary_completion_count_formula` and `nonzero_completion_count_formula` give the summands in (9), while `ordinary_ternary_count_formula` and `nonzero_ternary_count_formula` assemble the finite word-level count over all exponents relevant at length $L$.

[`DigitProductCheck.lean`](../lean/DigitProductCheck.lean) runs the executable zeroless-power scan and rechecks its result with `native_decide`. The verified list through exponent $5000$ is

$$
0,1,2,3,4,15,
$$

and the checked data $(t_s,s-\omega_s)$ are

$$
(1,0),(1,0),(2,2),(2,1),(3,3),(10,9).
$$

The theorem `known_ordinary_contribution_formula` proves (10) for the contribution of these six exponents for every $L\ge1$. It does not assert that the six exponents are complete through $2\cdot3^{45}$, so the global validity of (10) still depends on Saye's finite verification and Sloane's conjectural completeness statement. The generic identity (8), the analytic growth laws, multiplier averaging, almost-everywhere estimates, residual maximal-growth results, Hausdorff-dimension bounds, and the decimal A352463 enumeration remain informal.

[Repository](https://github.com/nikitamgrimm/math)
