# Logarithmic words at one index in several radices

The full binary and decimal words for $\lfloor\ln n\rfloor$ prefix the corresponding words for $n$ on arbitrarily late runs of $\gg n/\ln n$ consecutive indices. There are also such runs for the output $p_n$, the $n$-th prime. In each case both radices use the same index. All logarithms below are natural. [Math repository](https://github.com/NikitaMGrimm/math)

## The approximation exponent of the radices

Fix integer radices $b_1,\ldots,b_s\ge2$, with $s\ge2$ and some $b_j$ multiplicatively independent of $b_1$. Put $L_i=\ln b_i$. For positive integers $q$ define
$$
 d(q)=\min_{\substack{k_1=q\\ k_2,\ldots,k_s\in\mathbb Z_{\ge0}}}
       \left(\max_i k_iL_i-\min_i k_iL_i\right),
 \qquad
 \omega=\limsup_{q\to\infty}\frac{-\ln d(q)}{\ln q}.
\tag{1}
$$
The spread measures how close the radix powers can be when the exponent of $b_1$ is fixed. Taking each $k_i$ to be a nearest integer to $qL_1/L_i$ bounds the spread by a constant in the radices. Thus the minimum can be taken over a finite set for each $q$. It is positive since $L_1/L_j$ is irrational.

With $\|x\|$ denoting distance to the nearest integer, the same choice and comparison with the fixed first power give
$$
 \max_{i>1}L_i\|qL_1/L_i\|
 \le d(q)\le2\max_{i>1}L_i\|qL_1/L_i\|.
\tag{2}
$$
Hence $\omega$ is the simultaneous approximation exponent of $(L_1/L_i)_{i=2}^s$. To get $\omega\ge1/(s-1)$, partition the unit cube in dimension $s-1$ into $H^{s-1}$ cubes of side $1/H$. Two of the fractional multiples with indices $0,\ldots,H^{s-1}$ lie in the same cube. Their positive difference $q$ satisfies $d(q)\ll H^{-1}\le q^{-1/(s-1)}$. The resulting $q$ are unbounded since one coordinate is irrational. For the upper bound, any minimizing tuple has $k_i=O(q)$ and its spread is at least $|qL_1-k_jL_j|>0$. The effective lower bound for this linear form in two logarithms gives $d(q)\gg q^{-C}$ for an effective $C$ depending on the radices. Thus $\omega<\infty$. [Matveev, *An explicit lower bound for a homogeneous rational linear form in the logarithms of algebraic numbers. II*](https://www.mathnet.ru/eng/im314)

For two radices, $d(q)=L_2\|qL_1/L_2\|$ and $\omega=\mu(L_1/L_2)-1$, where $\mu(\xi)$ is the supremum of the $\gamma$ for which $|\xi-p/q|<q^{-\gamma}$ holds for infinitely many reduced rationals $p/q$. Indeed, dividing the distance-to-integer estimate by $q$ adds one to the exponent. Reducing the fraction only lowers its denominator, and approximants whose error tends to zero have unbounded reduced denominators for irrational $\xi$.

## Sharp common-prefix bound

For positive integers $u,v$ let $h_i(u,v)$ be the length of their longest common initial word in base $b_i$, allowing zero. Set $H(u,v)=\min_i h_i(u,v)L_i$.

**Theorem.** Along any sequence of pairs with $v/u\to\infty$,
$$
 \limsup\frac{H(u,v)}{\ln\ln(v/u)}\le\omega .
\tag{3}
$$
There is also an effective bound $H(u,v)\le C'\ln\ln(v/u)+O(1)$ for large $v/u$. Every fixed pair of powers $n^r,n^d$, with integers $1\le r<d$, attains the exponent in the sense that
$$
 \limsup_{n\to\infty}\frac{H(n^r,n^d)}{\ln\ln n}=\omega .
\tag{4}
$$
In particular, for positive integer targets of size $n^{a+o(1)}$ with $a>0$ and outputs whose ratio to the target is $n^{D+o(1)}$ with $D>0$, full matches in all the specified radices occur only finitely often.

**Proof.** Write $\ell_b(x)$ for the digit length of a positive integer $x$ and take $k_i=\ell_{b_i}(v)-\ell_{b_i}(u)$. These differences are eventually positive. If the common word has length $h_i\ge1$ and value $w$, dividing each integer by the radix power for its own suffix puts both normalized values in $[w,w+1)$, where $w\ge b_i^{h_i-1}$. Consequently
$$
 |\ln(v/u)-k_i L_i|\le\ln(1+1/w)\le b_i^{1-h_i}.
$$
For $h_i=0$ the same logarithmic difference is bounded by $L_i$ from the two word lengths. Thus $d(k_1)\ll e^{-H(u,v)}$ and $k_1\asymp\ln(v/u)$. Equation (1) gives (3), and the effective lower bound on $d$ gives the effective assertion. A full match in every radix would give $H(u,v)\ge\ln u$, which exceeds the bound for the stated polynomial growth rates.

For sharpness fix $0<\eta<\omega$ and choose arbitrarily large $q$ with $d(q)<q^{-\eta}$. In a minimizing tuple put $M=\max_i b_i^{k_i}$ and take $n=M$. For $a=r,d$,
$$
 1\le \frac{n^a}{b_i^{a k_i}}\le\exp(d\,d(q)).
$$
The leading word of length $h$ consisting of a 1 followed by zeros has normalized cell $[1,1+b_i^{1-h})$. Since $\exp(d\,d(q))-1\ll q^{-\eta}$, the two powers lie in this cell for $h=\lfloor\eta\ln q/L_i\rfloor-O_{d,b_i}(1)$ with a sufficiently large fixed subtraction. Their full lengths are of order $q$, so these cells test genuine prefixes. As $\ln\ln n=\ln q+O(1)$, letting $\eta$ increase to $\omega$ gives the lower bound in (4). The other direction follows from (3) with $v/u=n^{d-r}$.

## Full logarithmic words for integer outputs

Fix $\alpha,c>0$ and use the positive target $A(n)=\lfloor c(\ln n)^\alpha\rfloor$. The same-index hit means that the whole word for $A(n)$ begins the word for $n$ in every specified radix. Define
$$
 c_*=\frac{1}{L_1^\alpha\liminf_{q\to\infty} q^\alpha d(q)},
 \qquad 1/0=\infty,\qquad 1/\infty=0.
\tag{5}
$$

**Theorem.** If $c<c_*$, there are arbitrarily late runs of $\gg n/(\ln n)^\alpha$ consecutive hits, with $n$ the first index in the run. If $c>c_*$, there are only finitely many hits. In particular, every $c>0$ gives runs for $0<\alpha<\omega$ and only finitely many hits for $\alpha>\omega$.

**Exact test for a tuple.** Fix the nonnegative integer suffix lengths $(k_1,\ldots,k_s)$ and put $M=\max_i b_i^{k_i}$, $m=\min_i b_i^{k_i}$, $S=M/m-1$ and $f(x)=c(\ln x)^\alpha$. For sufficiently large $M$, put
$$
 a_0=\min\{a\in\mathbb Z_{\ge1}:f(Ma)<a+1\}.
\tag{6}
$$
The tuple admits a hit if and only if
$$
                 a_0 S<1,\qquad\text{equivalently}\qquad a_0(M-m)<m .
\tag{7}
$$
This applies at a finite positive $c=c_*$ as well. The strict inequality determines existence using the actual tuple and its rounded target.

**Proof of the test.** For an integer target value $a\ge1$, the base-$b_i$ prefix condition at suffix $k_i$ is $a b_i^{k_i}\le n<(a+1)b_i^{k_i}$. The intersection is
$$
 I_a=[Ma,m(a+1)).
\tag{8}
$$
This literal word test also holds when the upper endpoint starts a word of a new digit length. A hit requires $n\in I_a$ and $a\le f(n)<a+1$. The minimum in (6) exists since $f(Ma)=o(a)$ for fixed $M$. For large $M$ it exceeds 1, and minimality gives $f(M(a_0-1))\ge a_0$. Monotonicity yields $a_0\le f(Ma_0)<a_0+1$. Any hit has $f(Ma)\le f(n)<a+1$, so $a\ge a_0$. The nonempty cell gives $aS<1$ and hence (7). Conversely, under (7) the integer $Ma_0$ belongs to $I_{a_0}$ and has the right target. Equality in (7) would put $Ma_0$ at the excluded endpoint $m(a_0+1)$.

As $M\to\infty$ one has $a_0\sim c(\ln M)^\alpha$. The lower bound follows from $a_0>f(M)-1$. For every fixed $\varepsilon>0$, the candidate $a=\lceil(1+\varepsilon)c(\ln M)^\alpha\rceil$ satisfies $f(Ma)\sim c(\ln M)^\alpha$ and hence the strict test in (6).

**Proof of the threshold.** At a late hit let $q=k_1$. Since $n/A(n)\to\infty$, all suffix powers tend to infinity and $q\to\infty$. Equation (8) implies $A(n)S<1$, so $S\to0$ and $\ln M=qL_1+o(1)$. Since $d(q)\le\ln(M/m)\le S$, (7) implies along any infinite sequence of hits that
$$
 c L_1^\alpha q^\alpha d(q)\le1+o(1).
$$
Taking the lower limit proves the necessary inequality $c\le c_*$.

If $c<c_*$, choose a subsequence of minimizing tuples in (1) for which $a_0 S\le1-\varepsilon$ for a fixed $\varepsilon>0$. This is possible by (5), since on a subsequence with $c L_1^\alpha q^\alpha d(q)$ bounded away from 1 on the lower side, $\ln M=qL_1+o(1)$ and $S=e^{d(q)}-1\sim d(q)$. For both $a=a_0$ and $a=a_0+1$, the interval $I_a$ has length $m(1-aS)\gg_\varepsilon M$. Both intervals are contained in $[Ma_0,Ma_0+2M]$, on which the total increase of $f$ is $O_{c,\alpha}(1/\ln M)$ by differentiation and the estimate for $a_0$. The target at $Ma_0$ is $a_0$. If the floor stays there throughout $I_{a_0}$, use that interval. If it increases on that interval, monotonicity and the total variation bound give target $a_0+1$ throughout $I_{a_0+1}$. The chosen interval supplies $\gg M\asymp n/(\ln n)^\alpha$ consecutive integer hits. From (1), the lower limit in (5) is zero for $\alpha<\omega$ and infinite for $\alpha>\omega$, proving the asserted exponent ranges.

For two independent radices $b,B$ at $\alpha=1$, Hurwitz's theorem gives $\liminf_{q\to\infty}q\|q\ln b/\ln B\|\le1/\sqrt5$. Thus $c_*\ge\sqrt5/(\ln b\ln B)$. For $b=2$, $B=10$, the product $\ln 2\ln 10$ is below $\sqrt5$, so $c=\alpha=1$ is in the range of arbitrarily late runs. [Hurwitz, *Ueber die angenäherte Darstellung der Irrationalzahlen durch rationale Brüche*](https://doi.org/10.1007/BF01206656)

## Full logarithmic words for prime outputs

**Corollary.** For the output $p_n$ and the target $A(n)$ above, the same $c_*$ gives arbitrarily late runs of $\gg n/(\ln n)^\alpha$ consecutive indices when $c<c_*$ and only finitely many hits when $c>c_*$. In particular $\lfloor\ln n\rfloor$ prefixes $p_n$ simultaneously in binary and decimal on arbitrarily late runs of $\gg n/\ln n$ consecutive prime ranks.

**Proof.** Let $\pi(x)=\#\{p\le x:p\text{ prime}\}$ and $f_p(x)=c(\ln\pi(x))^\alpha$ for large real $x$. Then $\lfloor f_p(p_n)\rfloor=A(n)$. The prime number theorem with classical remainder gives $\pi(x)=\operatorname{li}(x)+O_A(x/(\ln x)^A)$ for each fixed $A>0$. In particular every interval of length $H\asymp X/(\ln X)^\alpha$ with endpoints of size $X$ contains $\asymp H/\ln X$ primes, uniformly for fixed length bounds. Subtract the two estimates with $A>\alpha+1$ and integrate $1/\ln x$ for the main term. Endpoint inclusions change the count by at most two. [Johnston and Yang, Corollary 1.3](https://arxiv.org/html/2204.01980v2)

Define $a_0$ by (6) with $f_p$ in place of $f$. The function is nondecreasing, and $\ln\pi(x)\sim\ln x$ gives $a_0\sim c(\ln M)^\alpha$ by the same lower and upper comparisons. Minimality still gives $a_0\le f_p(Ma_0)<a_0+1$. For a prime hit with output $x=p_n$ and target $a=\lfloor f_p(x)\rfloor$, the output must lie in $I_a$ in (8), so $a\ge a_0$ and $a_0S<1$. Along late hits, $x/a\to\infty$ and $S\to0$. The argument comparing $d(q)$ with $S$ now yields $c\le c_*$ along an infinite sequence of prime hits.

For $c<c_*$ take the same subsequence with fixed positive slack in $a_0 S$, using $a_0\sim c(\ln M)^\alpha$ for the prime target. Put $X=Ma_0$. Over $[X,X+2M]$ the increase in $\pi$ is $O(M/\ln X)$ by the interval estimate, and $\pi(X)\asymp X/\ln X$. Hence the increase in $\ln\pi$ is $O(M/X)$ and the variation of $f_p$ is $O(1/\ln M)$. The two cells $I_{a_0},I_{a_0+1}$ again give an interval of length $\gg M$ on which the floor has the correct value throughout. It contains $\gg M/\ln X$ primes, all of whose ranks form one consecutive run. Its first rank satisfies $n\asymp X/\ln X$, so the run has size $\gg n/(\ln n)^\alpha$ as claimed. At a finite positive $c=c_*$ the per-tuple inequality with $f_p$ is necessary. Prime existence at the boundary also requires a prime in a cell with the correct target, whose width may be below the scale used in the prime estimate.

## Exact checks

- Exhausted 60 tuples in radix pairs $(2,3)$, $(2,10)$ and $(3,5)$ with $1\le k_1\le5$, $1\le k_2\le4$ and target $\lfloor\ln n/\ln 2\rfloor$. For each target $a$ from 1 to 99 the scan intersected $[2^a,2^{a+1})$ with $I_a$ in (8). For these tuples $2^{100}>101m$, so $2^a>m(a+1)$ at every $a\ge100$. Integer division and bit lengths gave agreement with (7) for every tuple. A separate endpoint check with $M=4$, $m=3$, $a_0=3$ gave $a_0(M-m)=m$. At $n=12$ the radix-3 quotient is 4, and the upper endpoint is excluded.
- For each row below, $M=\max(2^q,10^k)$, the target is $a=\lfloor\ln(Ma)\rfloor$, and $Ma$ is an integer hit in both radices. The last two columns are the lengths of the common initial words of $M^2$ and $M^3$ in the indicated radices, verified by digit comparison.

| $q$ | $k$ | $a$ | Binary length | Decimal length |
| ---: | ---: | ---: | ---: | ---: |
| 10 | 3 | 9 | 21 | 2 |
| 93 | 28 | 68 | 7 | 57 |
| 196 | 59 | 140 | 393 | 2 |
| 485 | 146 | 342 | 10 | 293 |
| 2136 | 643 | 1487 | 4273 | 4 |

- For integer outputs through 30,000, the longest simultaneous binary and decimal run for $\lfloor\ln n\rfloor$ has length 784 and runs from $n=9{,}216$ through $9{,}999$, with target 9. Among the 3,245 prime outputs through 30,000, the longest run has length 99 and runs from rank 802 through rank 900, with target 6 and output endpoints 6,151 and 6,997. The logarithmic floors were certified by enclosing correctly rounded decimal logarithms, and prefix comparisons used the literal digit strings.
