# Binary words at the beginning of Zeckendorf words

The binary word of $74$ is `1001010`, and its Zeckendorf word is `100101001`. This agreement occurs infinitely often. More generally, fix any $g>0$ and test whether the full binary word of $n$ begins the Zeckendorf word of $\lfloor gn\rfloor$. The successful binary lengths eventually have gaps exactly $2,3,5$. Every multiplier gives at least one hit per binary length on average in the lower limit, and almost every multiplier gives a limiting average of one. [Math repository](https://github.com/NikitaMGrimm/math)

Let $F_0=0$, $F_1=1$, and $F_{j+2}=F_{j+1}+F_j$. A Zeckendorf word uses the weights $F_j$ for $j\ge2$, with digits in $\{0,1\}$ and no adjacent ones. The word starts at the largest occupied place. Call a binary word *admissible* if it has no adjacent ones. For integers $m\ge0$, let $B_m(g)$ count hits in $[2^m,2^{m+1})$, and let $H_g(X)$ count hits with $1\le n<X$. A zero output gives no hit.

## Exact block decisions and counts

The admissible words on $r$ places $F_2,\ldots,F_{r+1}$, allowing leading zeros, represent the integers in $[0,F_{r+2})$ once each in lexicographic order. Indeed a leading zero gives $[0,F_{r+1})$. A leading one forces the next digit to be zero and gives $[F_{r+1},F_{r+1}+F_r)$. The empty word and the single place $F_2$ start the induction. This proves existence, uniqueness, and ordering of the finite words. [Lekkerkerker, original report](https://ir.cwi.nl/pub/6922), [Zeckendorf, *A Generalized Fibonacci Numeration*, DOI 10.1080/00150517.1972.12430909](https://www.fq.math.ca/Scanned/10-4/zeckendorf.pdf)

For $r\ge0$, the largest admissible value on $r$ ordinary binary places is the truncation of the alternating word beginning with one, of value $A_r=\lfloor 2^{r+1}/3\rfloor$. Put $N_m=A_{m+1}$. List the admissible integers of binary length $m+1$ as $n_0<\cdots<n_{J-1}$. Then $n_0=2^m$ and $n_{J-1}=N_m$. The same words in Zeckendorf numeration represent $[F_{m+2},F_{m+3})$ in order, so $J=F_{m+1}$. The rank of $n_j$ in A003714, starting at zero, is $F_{m+2}+j$. The integer $F_{m+2}+j$ has Zeckendorf word equal to the binary word of $n_j$. [OEIS A003714](https://raw.githubusercontent.com/oeis/oeisdata/main/seq/A003/A003714.seq)

For an admissible input $n$ with bits $e_0\cdots e_m$ and $e_0=1$, write

$$
S_{m,k}(n)=\sum_{i=0}^m e_iF_{m+k+2-i},\qquad W_{m,k}(n)=F_{k+2-e_m},\qquad k\ge0.
\tag{1}
$$

Appending $k$ zeros gives the value $S_{m,k}(n)$. In an arbitrary admissible continuation on these $k$ places, the tail takes the integer values in $[0,F_{k+2})$ if $e_m=0$ and in $[0,F_{k+1})$ if $e_m=1$, because a terminal one forces the first suffix digit to be zero. Both widths are one for $k=0$. Thus the word is a prefix of $\lfloor V\rfloor$ with suffix length $k$ exactly when

$$
S_{m,k}(n)\le V<S_{m,k}(n)+W_{m,k}(n).
\tag{2}
$$

The endpoints are integers, so testing $V$ is equivalent to testing $\lfloor V\rfloor$. For fixed $m,k$, let $S_j=S_{m,k}(n_j)$ and adjoin $S_J=F_{m+k+3}$. By lexicographic order the cylinders partition $[F_{m+k+2},F_{m+k+3})$ with $S_{j+1}-S_j=W_{m,k}(n_j)$. Chang and Miller use the same consecutive zero-padded endpoints for a fixed leading block in the proof of Lemma 4.4. [Chang and Miller, *Benford's Law under Zeckendorf Expansion*, DOI 10.1080/00150517.2024.2413585](https://web.williams.edu/Mathematics/sjmiller/public_html/math/papers/BenfLawUnderZeckDecomp_ChangMiller.pdf)

**Theorem 1.** For all $m,k\ge0$, the number of hits with suffix length $k$ is

$$
\mathbf 1_{g\ge F_{m+k+2}/2^m}-\mathbf 1_{g\ge F_{m+k+3}/N_m}
+\sum_{j=0}^{J-2}\mathbf 1_{S_{j+1}/n_{j+1}\le g<S_{j+1}/n_j}.
\tag{3}
$$

For $m\ge4$ there is a hit at suffix length $k$ exactly when

$$
\frac{F_{m+k+2}}{2^m}\le g<\frac{F_{m+k+3}}{N_m}.
\tag{4}
$$

These intervals for different $k$ are disjoint. Equivalently, let $M$ be the largest index at least two with $F_M\le g2^m$. The block is successful exactly when such an $M$ exists, $M\ge m+2$, and $gN_m<F_{M+1}$. The suffix length is then $M-m-2$.

**Proof.** For each $j$, the indicator of (2) at $V=gn_j$ equals $\mathbf 1_{gn_j\ge S_j}-\mathbf 1_{gn_j\ge S_{j+1}}$. Sum over $j$ and pair consecutive terms. The two terms at the ends give the difference in (3). Each interior difference is one exactly when $gn_j<S_{j+1}\le gn_{j+1}$. Only finitely many $k$ can occur in a fixed block since $F_{m+k+2}\le gN_m$ is necessary.

To prove (4), we show that the smallest lower edge $S_j/n_j$ is at $2^m$ and the largest upper edge $S_{j+1}/n_j$ is at $N_m$. Set $M=m+k+2$. Since $F_{h+1}\le2F_h$ for $h\ge2$, each weight $F_{M-i}$ is at least $F_M/2^i$. Thus $S_{m,k}(n)\ge F_M n/2^m$, with equality at $n=2^m$.

For the upper edge set $R=F_{M+1}/N_m$. Since $e_1=0$ and $W_{m,k}(n)=F_{k+2}-F_ke_m$, maximizing $S_{m,k}(n)+W_{m,k}(n)-Rn$ amounts to maximizing

$$
\sum_{i=2}^m e_i(F_{M-i}-R2^{m-i})-F_ke_m.
$$

For a free tail beginning at position $i$, the alternating tail starting with one has value

$$
V_i=F_{M-i+1}-F_{k+2}-R A_{m-i+1}
$$

in this expression, with $V_{m+1}=0$. For the Fibonacci part, the lexicographically largest admissible tail padded with $k$ places has upper cylinder edge $F_{M-i+1}$. If $V_i\ge V_{i+1}$ at all $i$, backward induction makes the alternating tail optimal. Choosing zero leaves the best tail from $i+1$. Choosing one forces zero next and leaves the best tail from $i+2$, which completes the alternating tail. At $i=m$ the two values are the corrected weight of a one and zero.

Put $r=m-i$ and $D_r=A_{r+1}-A_r=(2^{r+1}+(-1)^r)/3$. The inequality $V_i\ge V_{i+1}$ is equivalent to $F_{k+r+1}/D_r\ge R$. For $r\ge2$, the formula for $D_r$ gives $D_{r+1}/D_r\ge5/3$. Also $3/2\le F_{h+1}/F_h\le5/3$ for $h\ge3$, by induction using $F_{h+2}/F_{h+1}=1+F_h/F_{h+1}$. At $r=0,1$ the denominators $D_r$ are one, and $F_{k+3}/D_2=F_{k+3}/3\le F_{k+1}$. Thus the smallest quotient for $0\le r\le m-2$ occurs at $m-2$. With $y=2^{m-1}$ one has

$$
\frac{N_m}{D_{m-2}}=
\begin{cases}
(8y-1)/(y+1),&m\text{ even},\\
(8y-2)/(y-1),&m\text{ odd},
\end{cases}
$$

which is at least seven for $m\ge4$. For $h=k+m-1$, the ratio $F_{h+4}/F_h=3F_{h+1}/F_h+2$ is at most seven. Since $M+1=h+4$, we obtain $F_{k+m-1}/D_{m-2}\ge R$. The largest admissible word $N_m$ therefore attains the maximum, and its upper edge is $F_{M+1}/N_m$.

The interval in (4) is nonempty since $F_{M+1}/F_M\ge3/2$ and $N_m/2^m<4/3$. Outside (4) the edge bounds exclude all hits. Inside it the first two terms of (3) contribute one and the other terms are nonnegative. Every extra interval in (3) lies in (4), since its left endpoint is a lower edge and its right endpoint is an upper edge. The upper endpoint for $k$ lies below the lower endpoint for $k+1$ because $N_m>2^m$. This proves all the block decisions. $\square$

Each extra interval in (3) comes from the gap between two neighboring admissible binary values. If their first differing bit is at index $i$, their common prefix $u$ has length $i$, starts with one, and ends with zero. The two words are $u0$ followed by the largest admissible suffix of length $m-i$, and $u1$ followed by zeros. These are respectively the last word in the left branch and the first in the right branch. Every such prefix with $2\le i\le m$ gives one pair. Its gap is $2^{m-i}-A_{m-i}=\lceil2^{m-i}/3\rceil$, the first-difference formula recorded by Jeffrey Shallit and N. J. A. Sloane. [OEIS A129761](https://raw.githubusercontent.com/oeis/oeisdata/main/seq/A129/A129761.seq)

We will also use the exact decisions for $V=gn^d$ with $0<d\le1$. Write $B_{m,d}(g)$ and $H_{g,d}(X)$ for the corresponding counts. Formula (3) holds with each input in a denominator raised to the power $d$. Its proof uses only that $gn^d$ is increasing. The extremal lower and upper edges stay at $2^m$ and $N_m$, since division by $n^d$ multiplies the old edge by the increasing factor $n^{1-d}$. The interval in (4) is therefore replaced by

$$
\frac{F_{m+k+2}}{2^{dm}}\le g<\frac{F_{m+k+3}}{N_m^d}.
\tag{5}
$$

For $m\ge4$ these intervals are nonempty and disjoint, by the same ratio bounds and $N_m>2^m$.

## Density and the three gaps between successful lengths

Write $\phi=(1+\sqrt5)/2$, $\psi=-1/\phi$, and set

$$
\alpha=\log_\phi 2-1,\qquad \ell=1-\log_\phi(4/3),\qquad
z_m(g)=\log_\phi(g\sqrt5)+\alpha m-2,\qquad t_m(g)=\{z_m(g)\}.
\tag{6}
$$

**Theorem 2.** For every fixed $g>0$, successful block indices have natural density $\ell$. Their consecutive gaps are eventually in $\{2,3,5\}$, and each occurs infinitely often. The limiting frequencies among the gaps are as follows.

| Gap | Frequency |
| ---: | ---: |
| 2 | $(\ell-1+2\alpha)/\ell$ |
| 3 | $(\ell+1-3\alpha)/\ell$ |
| 5 | $(\alpha-\ell)/\ell$ |

For $g=1$, the first gap of five is from $m=35$ to $m=40$, corresponding to lengths 36 and 41.

**Proof.** Binet's formula $F_M=(\phi^M-\psi^M)/\sqrt5$ follows from the recurrence and the initial terms. Divide the endpoints in (4) by $\phi^{m+k+2}/(\sqrt5\,2^m)$ and take logarithms to base $\phi$. The endpoints for $z_m(g)-k$ are $O(\phi^{-2M})$ and $\ell+O(2^{-m}+\phi^{-2M})$, where $M=m+k+2$. Here $N_m/2^m=4/3+O(2^{-m})$. For fixed $g$, the relevant suffix lengths have $k=\alpha m+O_g(1)$, so eventually the nonnegative suffix restriction is automatic. Consequently the actual block condition agrees with $t_m(g)\in[0,\ell)$ except in shrinking neighborhoods of the two endpoints.

The angle $\alpha$ is irrational. Otherwise some positive integral power of $\phi$ would be a positive integral power of two, which is impossible by conjugating $\phi$ to $\psi$. The orbit under rotation by $\alpha$ is equidistributed from every starting point. Each nonconstant Fourier mode has an average tending to zero by geometric summation, and trigonometric approximations from above and below give the interval averages. The shrinking endpoint neighborhoods therefore contain a zero-density set of orbit indices. This gives the density $\ell$ for the actual blocks.

Put $D=1-2\alpha$ and $E=\ell+1-3\alpha$. The first return to $[0,\ell)$ has this partition.

| Starting phase | Return time |
| --- | ---: |
| $[D,\ell)$ | 2 |
| $[0,E)$ | 3 |
| $[E,D)$ | 5 |

The comparisons $\phi^{36}<2^{25}$, $2^9<\phi^{13}$, $(4/3)^5<\phi^3$, and $\phi^7<(4/3)^{12}$ give $11/25<\alpha<4/9$ and $2/5<\ell<5/12$. These imply $0<E<D<\ell$. The first step adds $\alpha$ and misses. The second step returns precisely at $t\ge D$ by subtracting $D$ modulo one. The third step adds $3\alpha-1$ modulo one and returns the phases $t<E$ still under consideration. For $E\le t<D$, the fourth step wraps $t-2D$ to a phase above $\ell$, and the fifth adds $5\alpha-2$, giving a phase in $(0,\ell)$. Equidistribution gives the table of frequencies by dividing the three lengths by $\ell$. For each fixed gap size, changing a zero-density set of success indicators changes the frequency by zero, because a pattern of that size uses only a bounded number of successive positions. Thus the actual blocks have these same positive frequencies.

To control *all* late gaps, the endpoint errors must also be considered. The two endpoints lie on distinct rotation orbits. An equality $\ell-j\alpha\in\mathbb Z$ would make $(4/3)2^j$ an integral power of $\phi$. Conjugation forces the exponent to be zero, and $(4/3)2^j\ne1$ because its denominator has a factor three. Irrationality also excludes an endpoint returning to itself in any positive number of steps. Choose the two endpoint neighborhoods so small that visits to their union are separated by more than ten steps, by checking the first ten translates of both endpoints.

At phase zero, the surrounding visits to the interior of $[0,\ell)$ are at times $-2$ and $3$, with phases $D$ and $3\alpha-1$. At phase $\ell$ they are at times $-3$ and $2$, with phases $E$ and $\ell-D$. At either endpoint the other relative times strictly between those visits, apart from time zero, give phases strictly outside the interval. These assertions follow by substituting zero and $\ell$ into the rotation and using the bounds on $\alpha,\ell$. They persist in sufficiently small endpoint neighborhoods. Every sufficiently late discrepancy is therefore isolated between two genuine visits five steps apart. Changing the indicator there splits a gap of five into gaps of two and three, or joins two such gaps into a gap of five. This gives the exact eventual gap set. $\square$

The first four unscaled blocks contain the hits $1,2,8$ by (2). To certify the first gap of five, (4) reduces the rest of the calculation to an integer comparison. For $4\le m\le40$, take the largest $M$ with $F_M\le2^m$ and keep $m$ exactly when $M\ge m+2$ and $\lfloor 2^{m+2}/3\rfloor<F_{M+1}$. The complete list through $40$, including the initial blocks, is

$$
0,1,3,6,8,10,13,15,17,19,22,24,26,28,31,33,35,40.
$$

An integer certificate for the list and the gap is

```python
from bisect import bisect_right

F = [0, 1]
while F[-1] <= 2**40:
    F.append(F[-1] + F[-2])

successful = [0, 1, 3]
for m in range(4, 41):
    M = bisect_right(F, 2**m) - 1
    if M >= m + 2 and 2**(m + 2) // 3 < F[M + 1]:
        successful.append(m)

gap_five = [(a, b) for a, b in zip(successful, successful[1:]) if b - a == 5]
assert successful == [0, 1, 3, 6, 8, 10, 13, 15, 17, 19, 22, 24, 26, 28, 31, 33, 35, 40]
assert gap_five == [(35, 40)]
```

## A phase function for multiplicities

Let $C$ consist of the real numbers $x=\sum_{i\ge0}e_i2^{-i}$ whose first digit is $e_0=1$ and whose digits are admissible. Thus $C$ is compact with endpoints $1$ and $4/3$. The digits are unique on $C$. If two words first differ at $i$, the distance of their values is at least $2^{-i}/3$, since the smaller word has remaining tail at most $(2/3)2^{-i}$. Hence

$$
f(x)=\sum_{i\ge0}e_i\phi^{-i}
$$

is continuous on $C$. Each gap $(x_L,x_R)$ of $C$ comes from a prefix $u$ of length $i\ge2$ starting with one and ending in zero. The endpoints have the form $u0$ followed by the infinite alternating tail, and $u1$ followed by zeros. Indeed the complementary intervals arise at the successive splits into the two admissible children. Here $x_R-x_L=2^{-i}/3$ and $f(x_L)=f(x_R)$, since $\phi^{-i-1}/(1-\phi^{-2})=\phi^{-i}$. Extend $f$ continuously across each gap by this common value.

For $0<d\le1$, put $\ell_d=1-d\log_\phi(4/3)$ and define the half-open intervals and their multiplicity function by

$$
J_{u,d}=\left[\log_\phi\frac{f(x_R)}{x_R^d},\ \log_\phi\frac{f(x_R)}{x_L^d}\right),\qquad
P_d(t)=\mathbf 1_{[0,\ell_d)}(t)+\sum_u\mathbf 1_{J_{u,d}}(t).
\tag{7}
$$

For $d=1$, use $P=P_1$ and $\ell_1=\ell$. In general the ratio $f(x)/x^d$ on $C$ lies in $[1,\phi/(4/3)^d]$. To see this, truncate at $m+1$ digits, use the edge bounds proving (5) at $k=0$, and normalize by $\phi^{m+2}/(\sqrt5\,2^{dm})$. Binet's formula gives the claimed limits of the normalized value and the two bounding edges. At $1,4/3$ the ratios equal the two bounds. On a gap the ratio decreases between the endpoint values. Therefore for each intermediate value its first crossing, from the left on $[1,4/3]$, lies in $C$. This shows that $x\mapsto\log_\phi(f(x)/x^d)$ sends $C$ onto $[0,\ell_d]$ and that all intervals in (7) lie in $[0,\ell_d)$.

The intervals at depth $i$ have lengths $d\log_\phi(x_R/x_L)\asymp_d 2^{-i}$, and there are $O(\phi^i)$ of them. The $O(\phi^i)$ admissible prefixes of length $i$ cover $C$ with intervals of size $O(2^{-i})$, so $C$ has length zero. The gaps after applying $x\mapsto\log_\phi x$ have lengths summing to $\log_\phi(4/3)$, since that map is Lipschitz on $[1,4/3]$. It follows that

$$
\int_0^1 P_d(t)\,dt=\ell_d+d\log_\phi(4/3)=1,\qquad
\lvert\{t\in[0,1):P_d(t)=0\}\rvert=1-\ell_d.
\tag{8}
$$

Here and below $\lvert\cdot\rvert$ on a set of phases denotes Lebesgue measure.

### Local dimension of infinite multiplicity

Put $\sigma=\log_2\phi$. For each $0<d\le1$, the set $\{t:P_d(t)=\infty\}$ has Hausdorff dimension $\sigma$ in every nonempty open subinterval of $(0,\ell_d)$. It contains a dense $G_\delta$ there.

For the upper bound, cover points in infinitely many $J_{u,d}$ by the intervals at depths at least $h$. For any $q>\sigma$, the sum of the $q$-powers of their lengths is $O_d(\sum_{i\ge h}\phi^i2^{-qi})$, which tends to zero. For density, the interval centers at depths $i$ and $i+1$ are within $K\phi^{-i}$ of every point of $[0,\ell_d]$, for a fixed $K$. Indeed choose an $x\in C$ with the required phase, and keep its first $i$ digits. A split can follow immediately if the last retained digit is zero. Otherwise insert zero and split at $i+1$. Its right endpoint shares the retained prefix, changing $x$ by $O(2^{-i})$ and $f(x)$ by $O(\phi^{-i})$. The endpoint phase and the center of the associated interval are within the same bound of the required phase. Thus for every $h$ the union of the interiors at depths at least $h$ is open and dense in $(0,\ell_d)$. Their intersection is a dense $G_\delta$ by the Baire theorem.

For the matching dimension lower bound, fix $0<q<\sigma$ and a closed interval inside the desired open subinterval. Construct nested closed subintervals at depths $i_j$ increasing so fast that $i_{j+1}>i_j+1$. From each parent of length $r_{j-1}$, take equally many children of length $r_j=c2^{-i_j}$ inside interiors of $J_{u,d}$ at depths $i_j,i_j+1$, for a fixed small $c>0$. To obtain separated children, take target points inside each parent spaced by $4K\phi^{-i_j}$ and that far from its ends, then select an interval center within $K\phi^{-i_j}$ of each. There are $M_j\asymp r_{j-1}\phi^{i_j}$ children per parent, separated by at least a constant times $\phi^{-i_j}$. Choose $i_j$ large enough that $M_j\ge r_j^{-q}$, which is possible since $2^q<\phi$.

Divide each parent's mass equally among its children starting with total mass one. Each level-$j$ interval has mass at most $r_j^q$. For an interval of length $a$ with $r_j\le a<r_{j-1}$, at most two parents meet it. When $a<\phi^{-i_j}$, it meets only a bounded number of children and has mass $O(a^q)$. Otherwise it meets $O(a\phi^{i_j})$ children per parent, so its mass is $O(a r_{j-1}^{q-1})=O(a^q)$. A constant absorbs the mass of the initial parent. Summing the bound over any cover gives dimension at least $q$ for the nested intersection. Every point in it belongs to infinitely many interval interiors. Letting $q$ increase to $\sigma$ proves the assertion.

### The count for fixed multipliers

**Theorem 3.** Every $g>0$ satisfies

$$
\liminf_{X\to\infty}\frac{H_g(X)}{\log_2 X}\ge1.
\tag{9}
$$

For every positive integer $r$ and every $g>0$, the blocks with at least $r$ hits have positive lower density. For almost every $g>0$ one has $H_g(X)\sim\log_2 X$. In that same full-measure set, the frequency of $B_m(g)=j$ tends to $\lvert\{t:P(t)=j\}\rvert$ for each integer $j\ge0$, and the mean number of hits per successful block tends to $1/\ell$. Outside a set of multipliers of Hausdorff dimension at most $\sigma$, the identity $B_m(g)=P(t_m(g))$ holds for all sufficiently large $m$.

**Comparison with the finite counts.** For a prefix $u$ of length $i\le m$, let $n_L,n_R$ be the neighboring integers from the gap description after (4). Their normalized values satisfy $n_R/2^m=x_R$ and $n_L/2^m=x_L+O(2^{-m})$. The numerator of the associated extra interval in (3) is $S_{m,k}(n_R)$. The bits of $n_R$ beyond index $i$ are zero, so Binet's formula gives

$$
\frac{S_{m,k}(n_R)}{\phi^M/\sqrt5}=f(x_R)+O(\phi^{-2M+i}),\qquad M=m+k+2.
\tag{10}
$$

The error is bounded by the sum of a geometric progression of conjugate terms. On any compact multiplier interval in $(0,\infty)$ one has $k=\alpha m+O(1)$ for relevant intervals. For $i\le m$, the error in (10) is $O((\phi/4)^m)$, which is $O(2^{-m})$. In the phase coordinate $z_m(g)-k$, the endpoints of each extra interval thus differ from the two endpoints of $J_{u,1}$ by $O(2^{-m})$. The main band has the same bound by the proof of Theorem 2. These comparisons include neighborhoods of phase zero modulo one. The number of integer translates of the phase bands meeting the multiplier compact interval is bounded independently of $m$.

For each $m$, the differences involving depths $i\le m$ are contained in $O(\phi^m)$ endpoint neighborhoods of diameter $O(2^{-m})$ in $\log_\phi g$. The profile terms at depths $i>m$ are covered by $O(\phi^i)$ intervals of length $O(2^{-i})$ for each pair $(m,i)$. For any $q>\sigma$, the sum of the $q$-powers in these covers is bounded by

$$
O\left(\sum_m\phi^m2^{-qm}+\sum_i i\phi^i2^{-qi}\right)<\infty.
$$

Covering infinitely many discrepancies by the tails proves the claimed bound on their dimension. The logarithm is bi-Lipschitz on each compact multiplier interval, and a countable union of those intervals exhausts $(0,\infty)$.

**Averages.** Let $P^{(h)}$ denote the finite sum in (7) for $d=1$ restricted to depths at most $h$, including the main band. Its terms model the corresponding terms of (3) up to a zero-density set of blocks for every starting phase, by the endpoint comparisons and equidistribution. Each of the terms counted in (3) is nonnegative for $m\ge4$ after combining its first two terms. Thus the lower limit of the mean block count is at least $\int_0^1 P^{(h)}$ for each $h$. This tends to one by (8). Summing complete blocks and using monotonicity between binary cutoffs gives (9).

To pass from finite sums to the full profile almost everywhere, let $G\ge0$ be integrable on the circle. The measure of starting points with some forward average of $G$ above $v>0$ is at most $v^{-1}\int_0^1G$. For a proof, allow only lengths at most $q$ and mark the first $L$ orbit positions that start a witnessing interval. Select the interval at the first mark, skip marks it covers, and repeat. The selected intervals are disjoint and their total length is at least the number of marks. Their total sum of $G$ is bounded by the sum over the first $L+q$ orbit positions. After integration and rotation invariance, $L$ times the measure of the marked event is at most $(L+q)v^{-1}\int_0^1G$. Let $L$ and then $q$ tend to infinity.

Apply this estimate to $G=P-P^{(h)}$, with integral $O((\phi/2)^h)$ by the depth counts and lengths. For $v=(\phi/2)^{h/2}$ the resulting probabilities are summable in $h$. By Borel–Cantelli, almost every phase has all tail averages bounded by $v$ for sufficiently large $h$. The finite sums are step functions with convergent averages from every starting point. Hence the average of $P$ tends to one almost everywhere. The same argument gives the limiting frequencies of equality to a fixed $j$, since the change in that indicator upon truncation is bounded by $P-P^{(h)}$. The eventual equality of the finite counts with the profile transfers both conclusions to almost every multiplier. Combining the mean with the density $\ell$ of successful blocks gives the mean among those blocks. Squeezing $X$ between consecutive powers of two gives the asserted asymptotic in $X$.

Finally, a phase in the dense $G_\delta$ of infinite multiplicity belongs to arbitrarily many strict interval interiors. Any finite collection of those intervals has a common compact subinterval of positive length. Its inclusion in the corresponding finite intervals persists for all sufficiently large $m$ by (10). Every rotation orbit visits that subinterval with positive frequency. This gives positive lower density of blocks with at least $r$ hits for every $g$ and every $r$. $\square$

## Power outputs and the critical multiplier bands

The size threshold for full binary words is $d=\sigma$ in the range $0<d\le1$. If $d<\sigma$, (5) at $k=0$ already requires $g\gg(\phi/2^d)^m$, so every fixed multiplier gives finitely many hits. If $\sigma<d\le1$, every fixed multiplier gives bounded gaps between sufficiently late successful blocks. In fact the Binet comparison leading to (6) now uses $\alpha_d=d\log_\phi 2-1$ and the band $[0,\ell_d)$ for the phase $\{\log_\phi(g\sqrt5)-2+\alpha_d m\}$. If $\alpha_d$ is irrational, equidistribution gives density $\ell_d$. Every orbit visits an open subinterval with closure inside the band with bounded gaps, since its backwards translates form an open cover of the circle with a finite subcover. If $\alpha_d=u/v$ in lowest terms, then $0<\alpha_d\le\alpha<1/2$ implies $v\ge3$. Each rational orbit has spacing $1/v$ and therefore visits the band interior, since $\ell_d\ge\ell>1/3$. The shrinking errors preserve these interior visits at all late stages.

**Critical bands.** For $d=\sigma$, define

$$
a_k=\frac{\phi^{k+2}}{\sqrt5},\qquad
b_k=\frac{\phi^{k+3}}{\sqrt5(4/3)^\sigma},\qquad k\ge0.
\tag{11}
$$

These give disjoint bands $[a_k,b_k]$. Off their union there are finitely many hits. At an interior multiplier, every sufficiently large block has a hit at the designated suffix length $k$. At $g=a_k$, the late hits are exactly $n=2^m$ with $m+k$ even. At $g=b_k$, the late hits are exactly $n=N_m$, one per block.

**Proof.** Since $2^{\sigma m}=\phi^m$, the endpoints in (5) converge to (11). For a fixed $g$, only finitely many $k$ can occur since the lower endpoint grows as $\phi^k$ uniformly in $m$. Also $a_k<b_k<a_{k+1}$. This proves the assertions away from band endpoints.

At $g=a_k$, put $M=m+k+2$. The value at $2^m$ is $\phi^M/\sqrt5$ and belongs to the first cylinder exactly when $M$ is even, by the sign of the conjugate term and the cylinder width of at least one. For $n=2^m+\Delta$ with $\Delta\ge1$, the lower edge bound in Theorem 1 gives $S_{m,k}(n)\ge F_M(1+\Delta/2^m)$. Concavity gives $gn^\sigma\le (\phi^M/\sqrt5)(1+\sigma\Delta/2^m)$. The difference between these bounds is positive for all sufficiently large $m$, since the gain is at least a constant times $(\phi/2)^m$ and the conjugate error is $O(\phi^{-m})$. Here $\phi^2>2$. Thus the stated first indices exhaust the late hits at $a_k$.

At $g=b_k$, the difference between $N_m$ and $(4/3)2^m$ is between $1/3$ and $2/3$ in absolute value, with $N_m$ smaller. Hence $gN_m^\sigma=\phi^{M+1}/\sqrt5-\Theta((\phi/2)^m)$, which is below $F_{M+1}$ by a positive amount tending to zero. So $N_m$ lies in the last cylinder. For $n<N_m$, the upper edge bound at $d=1$ gives

$$
\frac{S_{m,k}(n)+W_{m,k}(n)}{n^\sigma}
\le\frac{F_{M+1}}{N_m^\sigma}(n/N_m)^{1-\sigma}.
$$

Here $F_{M+1}/N_m^\sigma=g(1+O(2^{-m}))$ and $(n/N_m)^{1-\sigma}\le1-(1-\sigma)(N_m-n)/N_m$. The bound is at most $g$ when $N_m-n$ exceeds a fixed constant. For the remaining $n<N_m$, the mean value theorem gives $gn^\sigma=F_{M+1}+o(1)$, whereas their upper endpoints are integers at most $F_{M+1}-1$. Thus $N_m$ is the sole late hit in each block at $b_k$. $\square$

**Critical multiplicities.** Inside the $k$-th band, write $t=\log_\phi(g/a_k)\in(0,\ell_\sigma)$. For almost every such multiplier the block count is eventually the fixed finite integer $P_\sigma(t)$, so $H_{g,\sigma}(X)\sim P_\sigma(t)\log_2 X$. The multipliers for which $B_{m,\sigma}(g)\to\infty$ have Hausdorff dimension $\sigma$ in every nonempty open subinterval of the band and contain a dense $G_\delta$ there.

For the proof, $k$ is fixed in (10). At depth $i\le m$ the endpoints of the finite interval differ from those of $J_{u,\sigma}$ by $O(2^{-m}+\phi^{i-2m})$. The widths of both are $O(2^{-i})$, since they are $\sigma$ times the logarithm of the ratio of the two binary endpoints, in the finite and infinite cases respectively. Fix $q>\sigma$ and take $0<\theta<1$ with $(1+q)\theta<2q$. For $i\le\theta m$, cover endpoint discrepancies by neighborhoods of the indicated error width. With the main band endpoints included, the total $q$-sum at stage $m$ is

$$
O\left(\phi^{\theta m}2^{-qm}+\phi^{((1+q)\theta-2q)m}\right).
$$

For $i>\theta m$ cover the finite and limiting intervals themselves, also including the depths beyond $m$ present only in the limiting profile. This has stage $q$-sum $O(\sum_{i>\theta m}\phi^i2^{-qi})$. Both bounds are summable in $m$. The set of infinite disagreement therefore has dimension at most $\sigma$. In particular equality holds eventually almost everywhere, and (8) gives finiteness of the profile almost everywhere.

The limsup of the interiors of $J_{u,\sigma}$ contains a dense $G_\delta$ and has dimension $\sigma$ locally, by the local dimension proof for (7). At every phase in this limsup, each finite collection of its strict inclusions persists in the actual intervals for all sufficiently large $m$. Thus the block count tends to infinity. Conversely a diverging block count requires an infinite profile or infinite disagreement, both of dimension at most $\sigma$. The change of variable from phase to multiplier is locally bi-Lipschitz, proving the stated local dimension.

## The reverse prefix

The full Zeckendorf word of $n$ begins the ordinary binary word of $n$ exactly for $n=1,2$. If $2^m\le n<2^{m+1}$, then $F_{m+2}\le2^m$ by the recurrence, so the Zeckendorf length is at least the binary length. A reverse prefix would therefore require equal words. For each position $j\ge2$, the weight $F_{j+2}$ is strictly smaller than $2^j$. Equal words representing the same value can use only the two lowest places. The word `11` is inadmissible, leaving $1,2$.

At any fixed $g>0$, there are only finitely many $n$ whose Zeckendorf word is a prefix of the binary word of $\lfloor gn\rfloor$. If the largest occupied Fibonacci place of $n$ is $F_M$, reading the word in binary gives at least $2^{M-2}\gg n^{\log_\phi 2}$ since $n<F_{M+1}$. Every binary integer beginning with that word is at least this large, and $\log_\phi 2>1$.

## Exact counts in unscaled blocks

The first hits are $1,2,8,74,82,84,266,273,288,1033,1034,10920$. The table gives counts and smallest hits in selected blocks. There are 248 hits across the 257 blocks $4\le m\le260$.

| Block index $m$ | Hits $B_m(1)$ | Smallest hit |
| ---: | ---: | ---: |
| 3 | 1 | 8 |
| 6 | 3 | 74 |
| 8 | 3 | 266 |
| 10 | 2 | 1,033 |
| 13 | 1 | 10,920 |
| 24 | 4 | 18,107,025 |
| 31 | 6 | 2,493,809,154 |
| 35 | 2 | 34,713,175,114 |
| 40 | 5 | 1,258,577,019,977 |

| Hits per block | Blocks among $4\le m\le260$ |
| ---: | ---: |
| 0 | 154 |
| 1 | 30 |
| 2 | 28 |
| 3 | 25 |
| 4 | 14 |
| 5 | 5 |
| 6 | 1 |

These counts follow from an integer search on admissible prefixes. For $m\ge4$ use (4) to select the suffix length $k$, if one exists. After fixing a prefix of binary value $u$ ending in bit $e$, with $r$ binary positions unfilled, its input range is contained in $[u2^r,u2^r+A_{\max(r-e,0)}]$. For this $k$ its output cylinder is $[S,S+F_{r+k+2-e})$, where $S$ is the value of the fixed prefix followed by $r+k$ zeros. Discard the prefix if the first interval and the cylinder are disjoint. Otherwise try each admissible next bit until $r=0$, where (2) gives the individual test. At the unscaled multiplier the pointwise asymptotic conclusion of Theorem 3 is the lower bound (9).
