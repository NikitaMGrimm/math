# Fourier spectra of joint prefix–suffix multipliers

Fix an integer radix $b\ge2$. A positive integer $n$ is a joint hit for a real value $V$ if the entire ordinary base-$b$ word of $n$ occurs at both ends of the word of $\lfloor V\rfloor>0$. The two copies may overlap. For example, $11\cdot91^2=91091$ gives a decimal joint hit at $n=91$. Write $L=\ell_b(n)$ for the word length and $N=b^L$, so $N/b\le n<N$. With $s\ge0$ extra digits and $q=b^s$, the exact test is

$$
 nq\le V<(n+1)q,\qquad \lfloor V\rfloor\equiv n\pmod N. \tag{1}
$$

For real $d>1$, let $E_d$ be the set of multipliers $g>0$ giving infinitely many distinct joint hits for $V=gn^d$. For $a,c>0$ and an infinite set of lengths $\mathcal L\subseteq\mathbb N$, let $F_{a,c}(\mathcal L)$ be the analogous set for $V=gb^{\lfloor cn^a\rfloor}$ with $L\in\mathcal L$.

We use $e(t)=\exp(2\pi i t)$ and $\widehat\mu(\xi)=\int e(-\xi x)\,d\mu(x)$. The Fourier dimension $\dim_F S$ is the supremum of $0\le t\le1$ for which a nonzero finite positive measure carried by $S$ has $|\widehat\mu(\xi)|\ll (1+|\xi|)^{-t/2}$. Carried means $\mu(\mathbb R\setminus S)=0$. Our lower bounds produce measures with compact support inside the indicated set. A local assertion on an open set applies in every nonempty open subinterval of that set. All logarithms without a base are natural.

## Real powers in the multiplier coordinate

For every real $d>1$, locally on $(0,\infty)$,

$$
 \dim_H E_d=\frac{d-1}{d},\qquad
 0<\dim_F E_d\le\min\left(\frac{d-1}{d},\frac2d\right). \tag{2}
$$

The Hausdorff measure at the displayed dimension is infinite locally. The set is Lebesgue null and contains a dense $G_\delta$. The Fourier upper bound gives strict inequality with the Hausdorff dimension when $d>3$. For $1<d\le3$ the image of $E_d$ under $g\mapsto g^{-1/(d-1)}$ has Fourier dimension zero. This map preserves Hausdorff dimension on compact positive intervals. The exact positive Fourier dimensions in (2) remain open here.

The Hausdorff assertions and Fourier positivity for $d\ge2$ are due to Paper 19 of this collection, Nikita Maximilian Grimm, *Indices at both ends of polynomial and exponential values*, Theorem 1.2 and §§3 and 5. The cell proofs below also give positivity at every $1<d<2$.

### Cells and Hausdorff dimension

Put $D=d-1$. On a compact positive multiplier interval, (1) gives $q\asymp N^D$, with boundedly many choices of $s$ at each $L$. Each legal integer output $Y$ gives the half-open cell $[Y/n^d,(Y+1)/n^d)$. The case $s=0$ gives only bounded $n$ on such an interval. For $q\ge N$, all the legal outputs at $n$ are

$$
 Y=(q+1)n+jN,\qquad 0\le j<q/N. \tag{3}
$$

For $0<s<L$, the two copies agree on their overlap precisely when the word of $n$ has period $s$. Its first $s$ digits then determine the entire output by repetition. Equivalently, with $v=\lfloor n/q\rfloor$,

$$
 Y=(q+1)n-vq,\qquad n\equiv v\pmod{N/q}. \tag{4}
$$

To see (4), the $s$ appended digits must form $n\bmod q$, so $Y=qn+n-vq$. Its residue modulo $N$ is $n$ exactly under the displayed condition. These formulas give $O(N^D)$ cells per level, since the overlapping case has at most $q$ repeating blocks. Their lengths are $O(N^{-d})$. Summing lengths gives nullity, and summing the powers of the lengths gives the Hausdorff upper bound in (2).

For the lower bound, choose $s\to\infty$ with $\{s/D\}\to\theta$, and take $L=\lfloor s/D\rfloor+l$ for a fixed integer $l$. The braces denote fractional part. For $x=n/N$, the left endpoint of the prefix interval, before imposing the suffix, is

$$
 f_N(x)=\frac{q}{N^D}x^{-D}. \tag{5}
$$

On $1/b\le x\le1$ it converges in every fixed derivative to $b^{D(\theta-l)}x^{-D}$. The closed ranges of these limiting maps, as $l$ varies, tile the positive axis with adjacent endpoints shared. Inside any given open multiplier interval choose a smaller working interval $I$ with closure in the interior of one of these ranges. Fix the corresponding levels and $q$. The maps and their inverses there have derivatives of first order bounded in magnitude above and away from zero.

Take balls centered at legal cell midpoints with radii $r_n=n^{-d}/4$. For $\beta=D/d$, the enlarged radii $r_n^\beta$ are comparable to $1/q$. The coverage at each large selected level follows in three cases.

- If $1<d<2$, the first $s$ digits form an integer $q/b\le w<q$. Its infinite periodic value is $w/(q-1)$. The normalized input differs from this value by at most $1/N$, also when every digit equals $b-1$. The cell midpoint is $f_N(w/(q-1))+O(N^{-1})$. As $q=o(N)$, consecutive midpoints have gaps comparable to $1/q$.
- If $d=2$ and $q\ge N$, take the cell with $j=0$ for each $n$. If $q<N$, then $N/q$ is fixed on the selected levels and $v$ in (4) is bounded. Shrink $I$ away from the finitely many limiting boundaries of $v$, so (4) selects one fixed progression of $n$. The centers on either grid are $f_N(n/N)+O(N^{-1})$. A sufficiently large fixed stride makes their gaps comparable to $1/N$.
- If $d>2$, choose a fixed stride of $n$ large enough to make their prefix intervals disjoint, using the derivative bound in (5). The intervals have length comparable to $1/N$ and gaps $O(1/N)$. Each holds $q/N$ legal cells with spacing $N/n^d\asymp1/q$.

In each case the enlarged balls cover at least a fixed positive proportion of every fixed subinterval of $I$ at all sufficiently large selected levels. In the last case this follows by counting the disjoint prefix intervals wholly inside the subinterval and covering a fixed proportion of each. The decreasing tail unions inherit the same lower proportion. By the Lebesgue density theorem their intersection has full measure on $I$. The one-dimensional mass transference principle now gives infinite $\beta$-dimensional measure there for the original limsup. Every tail union of interiors of the legal cells is dense on $(0,\infty)$ by these grids, so the intersection of the open tail unions is a dense $G_\delta$ contained in $E_d$. [Beresnevich and Velani, Theorem 2](https://annals.math.princeton.edu/2006/164-3/p06)

For comparison with Fourier dimension, the energy identity on the real line is

$$
 I_t(\mu)=\iint |x-y|^{-t}\,d\mu(x)d\mu(y)
       =C_t\int |\widehat\mu(\xi)|^2|\xi|^{t-1}\,d\xi,
 \qquad 0<t<1.
$$

It follows by expressing $|x|^{-t}$ as a positive integral of Gaussians $e^{-\pi r x^2}$ against a constant times $r^{t/2-1}\,dr$ and Fourier transforming each Gaussian. Finite energy gives the dimension bound $\dim_H S\ge t$ for a nonzero measure carried by $S$. In fact the measure restricted to a positive-mass subset where its potential $\int|x-y|^{-t}d\mu(y)$ is bounded has ball masses $O(r^t)$. This proves $\dim_F S\le\dim_H S$ by taking energies of order below the decay exponent in the definition of $\dim_F$.

### Fourier estimates for local tests

Two estimates will be used for both families. Write $\|y\|$ for the distance to the nearest integer and $U_\mu(T)=\sup_{|\xi|\ge T}|\widehat\mu(\xi)|$. A smooth majorant of the arc $\|y-y_0\|\le\delta$ is obtained by periodizing $\rho((y-y_0)/\delta)$, with $\rho\ge0$ a fixed compactly supported smooth function at least one on $[-1,1]$. Its coefficients have bounds $C_m\delta(1+\delta|h|)^{-m}$ by change of variable and integration by parts. The mean is $O(\delta)$, the absolute coefficient sum is $O(1)$, and the coefficient tail at $|h|\ge M$ is $O_m((1+\delta M)^{-m})$, using a larger derivative order in the coefficient bound.

For a fixed smooth bump translated and dilated to width $w>0$, denote the resulting cutoff by $\chi$. Its transform is bounded by $C_m w(1+w|\eta|)^{-m-2}$. Splitting the convolution at $|\eta|=|\omega|/2$ gives

$$
 |\widehat{\chi\mu}(\omega)|\ll_m
 U_\mu(|\omega|/2)+\mu(\mathbb R)(1+w|\omega|)^{-m}. \tag{6}
$$

The constants are uniform in the location and scale of the bump.

Consider $d>2$. For each $n,q$ majorize the prefix interval by a cutoff $\chi_n$ of width $C/N$. The translates have bounded overlap since for each $q$ the left endpoints $q n^{-D}$ have spacing comparable to $1/N$. The suffix condition is majorized by the arc of radius $1/N$ centered at $n/N$ in the variable $n^d g/N$. If $|\widehat\mu(\xi)|\ll(1+|\xi|)^{-t/2}$ for $0<t\le1$, the constant terms of these arc tests cost $O_\mu(N^{-1})$ in total, by bounded overlap. At the nonzero frequencies $\omega=h n^d/N$, (6) costs $O_\mu(|\omega|^{-t/2})$ and a remainder $O_\mu(N^{-4})$, using $w|\omega|\gg |h|N^{d-2}$ and choosing $m$ large. Summing the first part with the coefficient bounds costs $O(n^{-dt/2})$ per $n$. Indeed

$$
 N^{-1}(n^d/N)^{-t/2}
 \sum_{h\ge1}h^{-t/2}(1+h/N)^{-m}\ll n^{-dt/2}.
$$

The level mass is $O_\mu(N^{-1}+N^{1-dt/2})$. For $t>2/d$ this is summable over $N=b^L$, so Borel–Cantelli gives zero mass to $E_d$ in the compact interval. Exhausting the positive axis proves the Fourier upper bound. For $d\le2$ the Hausdorff upper bound gives (2). If only $O(N^\sigma)$ indices are eligible at each level, for a fixed $0\le\sigma\le1$, the same estimate for $d>2$ changes the nonzero-mode cost to $O(N^{\sigma-dt/2})$. The Fourier dimension of the restricted set is then at most $2\sigma/d$.

### Constructing positive Fourier dimension

Use the working interval and subsequence from (5), shrinking $I$ if needed. We first identify a smooth grid of actual outputs. For the overlapping case $1<d<2$, write $L=ks+r$ with $0\le r<s$, and set $C=b^r$, $M=q/C$ and $A=1+q+\cdots+q^{k-1}$. Split the repeating $s$-block as $w=Mv+t$, $0\le t<M$. Concatenation gives the exact identities

$$
 n=CAw+v=(qA+1)v+CAt,qquad Y=qn+Ct+v. \tag{7}
$$

After $k$ copies of $w$ come its first $r$ digits with value $v$. The digits appended to $n$ consist of the remaining $s-r$ digits and then these $r$ digits. In particular both $n$ and $Y$ are affine on a slice of either digit block.

If $1/D$ is nonintegral, then $r/s\to\{1/D\}>0$. If $1/D$ is integral and $l<0$, eventually $r=s+l$. In either case set $t=0$ and vary $x=v/C$ in the interior of $[1/b,1]$. The mesh denominator $Q=C$ satisfies $Q\ge N^\kappa$ for some fixed $\kappa>0$. If $1/D$ is integral and $l\ge0$, then $r=l$ for large $s$. Shrink the working interval away from the finitely many boundaries corresponding to $v/C$, fix one $v$, and vary $x=t/M$ with $Q=M\asymp q$. When $r=0$ take $v=0$ and require $t\ge M/b$ for the leading digit. Since $N=Cq^k$, the normalized affine expressions $n/N$ and $Y/(qN)$ have the same limiting affine coordinate, either $x$ or $(v+x)/C$.

For $d\ge2$, use one legal output per eligible input, taking $j=0$ in (3) and fixing $v$ in (4) on an overlapping quadratic band. Eligible inputs form a progression of fixed integer step $m$. The coordinate $x=n/N$ then has mesh $m/N$, allowing a translation of the grid. Take $Q=N/m$. In all cases, for $1/4\le z\le3/4$, the maps

$$
 F_{N,z}(x)=\frac{Y(x)+z}{n(x)^d} \tag{8}
$$

converge uniformly in every fixed derivative on compact input interiors to a positive multiple of a positive affine coordinate to the power $-D$. This follows from the affine numerator and denominator above, and from $q/N^D$ tending to a positive limit. The derivatives of every fixed positive order therefore have constant signs and magnitudes bounded above and away from zero for large $N$, uniformly in $z$. The limiting range contains the working interval, and $N^\kappa\le Q\ll N$ after choosing $\kappa>0$ sufficiently small.

Take a smooth nonnegative density $\psi$ compactly supported in $I$ and a smooth probability density $\omega$ compactly supported in $(1/4,3/4)$. At a selected level replace $\psi(g)\,dg$ by

$$
 \int H\,d\nu_N=\frac1Q\sum_{x\ \text{on the grid}}\int
 (H\psi)(F_{N,z}(x))\,|\partial_x F_{N,z}(x)|\,\omega(z)\,dz. \tag{9}
$$

Sum on a fixed compact input interval containing the preimages of $\operatorname{supp}\psi$ in its interior for every $z$ at large $N$. The affine dependence on $z$, with slope $n(x)^{-d}$, makes the new density smooth. Its support is in the old support and in the interior of legal cells. For $V=|\xi|\le Q^{1/2}$, Riemann summation and change of variable for each $z$ give

$$
 |\widehat\nu_N(\xi)-\widehat\psi(\xi)|\ll_\psi (1+V)/Q.
$$

The Riemann error follows from the bound $O_\psi(1+V)$ on the first derivative of the sampled integrand. For $V\ge N^{d+1}$, integration by parts $h$ times in $z$ gives $|\widehat\nu_N(\xi)|\ll_{\psi,h}(N^d/V)^h$. All the differentiated amplitudes in $z$ are uniformly bounded, while the phase derivative is $\asymp V/N^d$ and is constant in $z$.

For $Q^{1/2}\le V\le N^{d+1}$, partial summation reduces (9) to unweighted exponential sums on arbitrary subintervals of the grid, normalized by $Q$. At $V\le Q^{3/2}$ the second derivative test gives $O(V^{1/2}/Q+V^{-1/2})=O(Q^{-1/4})$. The second derivative in the integer grid index is comparable in magnitude to $V/Q^2$. At $V>Q^{3/2}$ use van der Corput differencing with $H_0=\lfloor Q^{1/4}\rfloor$. The squared normalized sum is bounded by $O(H_0^{-1})$ plus a constant times the largest normalized shifted difference sum for $1\le h\le H_0$. For a phase $V F(x)$ the new frequency is $Vh/Q$, with phase function

$$
 \int_0^1 F'(x+th/Q)\,dt.
$$

Every fixed derivative bound and sign persists for the finitely many differencing steps, using a slightly larger compact input interval. The new frequency is at least $Q^{1/2}$ and is at most $VQ^{-3/4}$. Since $N^{d+1}\le Q^{(d+1)/\kappa}$, finitely many steps suffice to reach the second derivative range on each branch. Repeated square roots give $O(Q^{-\eta})$ for some fixed $\eta>0$, uniformly in $z$ and the subinterval. [Olivier Robert, *On van der Corput’s $k$-th derivative test for exponential sums*, §3.1 and §3.3](https://perso.univ-st-etienne.fr/rool6510/robert-2015-indag.pdf)

The three estimates and rapid decay of $\widehat\psi$ show that

$$
 \sup_\xi (1+|\xi|)^\tau |\widehat\nu_N(\xi)-\widehat\psi(\xi)|\longrightarrow0
 \quad\text{if }0<\tau<\min\left(\tfrac12,\frac{\kappa\eta}{d+1}\right). \tag{10}
$$

In the last range take $h>(d+1)\tau$. Start with a smooth probability density in $I$ and repeat (9) at increasing levels, making the weighted errors summable and the total change at frequency zero less than $1/2$. At each step the support is compact, lies in the previous support and is contained in legal cells. A weak subsequential limit has positive mass by the estimate at zero. The transforms telescope and satisfy the decay with exponent $\tau$. The limit is supported in the intersection of the compact supports, so every support point has a hit at each selected level. This proves the positive lower bound in (2).

## The inverse coordinate through the cubic endpoint

Set $u=g^{-1/D}$ and work on a compact positive $u$-interval. We show that every measure with $|\widehat\mu(\xi)|\ll (1+|\xi|)^{-t/2}$ for $t>0$ gives the inverse-coordinate limsup mass zero when $1<d\le3$.

If $1<d<2$, inversion of the prefix interval in (1) gives $q^{1/D}u=n+O(1)$. The repeating-block approximation gives $(q-1)n/N=w+O(q/N)$. Thus every legal cell at these $L,s$ satisfies

$$
 \|\Lambda_{L,s}u\|\ll q/N,qquad
 \Lambda_{L,s}=\frac{(q-1)q^{1/D}}{N}\asymp q.
$$

The periodized majorant with radius $\delta\asymp q/N$ has integral $O_\mu(\delta+\Lambda_{L,s}^{-t/2})$ by its constant term and its bounded absolute coefficient sum. Both terms are summable over levels since $q\asymp N^D$ with $0<D<1$. There are boundedly many $s$ at each level on the compact interval.

For $2\le d<3$ and $q\ge N$, put $J=q/N$ and $Q=(q+1)^{1/D}$. In an entire legal cell, write $gn^d=(q+1)n+jN+z$ with $0\le j<J$ and $0\le z<1$. Taylor expansion gives

$$
 Qu=n\left(1+\frac{jN+z}{(q+1)n}\right)^{-1/D}
       =n-\frac{j}{DJ}+O(N^{-1}). \tag{11}
$$

The linear term changes by $O(1/q)$ when $(jN+z)/(q+1)$ is replaced by $j/J$, and the quadratic remainder is $O(1/n)$. Modulo one the allowed values of $Qu$ lie within $O(N^{-1})$ of the $J$ points $-j/(DJ)$. Summing translated copies of the single-arc majorant of this width gives mean $O(J/N)$ and coefficient bounds at $h\ne0$ of the form

$$
 C_m N^{-1}(1+|h|/N)^{-m}
      \min\left(J,\frac{C}{\|h/(DJ)\|}\right),
$$

with the minimum interpreted as $J$ at an integer. The second factor follows from the finite geometric series. In a block of $J$ consecutive $h$, split into boundedly many subblocks of length at most $DJ/2$ for large $J$. On each, the fractional parts run over a half-circle with spacing $1/(DJ)$. Summing the reciprocal distances from the nearest integer, with the cap at $J$, gives $O_D(J\log(2J))$ per block. Bounded $J$ satisfies the same estimate directly. Since $J\ll N$, summing over the blocks with the smooth factor gives absolute coefficient sum $O_D(\log(2J))$. Applying power decay at the frequencies $hQ$ bounds the level mass by

$$
 O_\mu\bigl(J/N+Q^{-t/2}\log(2J)\bigr).
$$

This is summable since $J/N\asymp N^{d-3}$ and $Q\asymp N$. The remaining case is $d=2$ and $q<N$. Formula (4) with bounded $v$ gives $(q+1)u=n+v+O(N^{-1})$ on the legal cells. One arc of radius $O(N^{-1})$ in $(q+1)u\bmod1$ gives a summable bound as above.

At $d=3$, $Q=\sqrt{q+1}\asymp N$ and $J\asymp N$. Write $y=Qu$ and $\Delta=n-y$. We have $0\le\Delta\le3/5$ for all large levels, by the exact expression in (11) and its Taylor estimate at $D=2$. Subtracting $(q+1)n$ from $(q+1)n^3/y^2$ gives the identity

$$
 j+z/N=\frac{q+1}{N}\left(2\Delta+\frac{3\Delta^2}{y}+\frac{\Delta^3}{y^2}\right). \tag{12}
$$

Choose a smooth one-periodic function $H$ equal to $x^2$ on $[0,3/5]$, by smoothly cutting off $x^2$ on a containing interval of length less than one and periodizing. Since $2J$ and $n$ are integers, the first term in (12) is congruent to $-2JQu+O(1/N)$ modulo one. The cubic term is $O(1/N)$, and $H(-\{Qu\})=\Delta^2$. We obtain

$$
 \left\|2JQu-G_N(u,\{Qu\})\right\|\ll N^{-1},
 \qquad G_N(u,v)=\frac{3Q}{Nu}H(-v). \tag{13}
$$

The first derivatives of $G_N$ are uniformly bounded on the compact interval times the circle. To bound the mass in (13), cover the $u$-interval and the circle coordinate $v$ by intervals of width $\epsilon=N^{-\kappa}$ up to fixed factors, where $0<\kappa<\min(1/4,t/4)$. Use smooth cutoffs of bounded overlap that majorize the intervals, with periodizations for $v$. There are $O(\epsilon^{-2})$ product boxes. In each box, (13) constrains $2JQu\bmod1$ to an arc of width $O(\epsilon)$ about the value of $G_N$ at the box center. Majorize this arc by another smooth periodic cutoff.

In the sum of box integrals the constant Fourier mode of the last arc costs $O_\mu(\epsilon)$ by bounded overlap in $u$ and $v$. For its nonzero modes $h$, discard the tail at $|k|\ge J$ in the Fourier series of the $v$-cutoff. This costs $O_{\mu,m}(\epsilon^{-2}(1+\epsilon J)^{-m})$ by the coefficient bounds. All the combined frequencies $(2Jh+k)Q$ that remain have absolute value at least $JQ\asymp N^2$. By (6) for the cutoff in $u$, their contributions are bounded in total by

$$
 O_{\mu,m}\left(\epsilon^{-2}\bigl(N^{-t}+(1+\epsilon N^2)^{-m}\bigr)\right),
$$

using the bounded absolute coefficient sums of both circle cutoffs. These bounds decay by a fixed power of $N$ for sufficiently large $m$. Borel–Cantelli on compact intervals proves Fourier dimension zero also at $d=3$.

## Palindromic indices

Let $S_d\subseteq E_d$ require the index word to be a palindrome. Put $K=1/(d-1)$. If $K$ is a positive integer, the allowed open set is

$$
 \mathcal A_d=(1,\infty)\ \cup\!
 \bigcup_{\substack{v\ge1\\v\text{ palindromic in base }b}}
      \bigl((v+1)^{-1/K},v^{-1/K}\bigr). \tag{14}
$$

Then $S_d\subseteq\mathcal A_d$. Otherwise set $\mathcal A_d=(0,\infty)$. Locally on $\mathcal A_d$ the Hausdorff dimension is

$$
 \dim_H S_d=\begin{cases}
     (d-1)/(2d),&1<d\le2,\\
     \min\bigl(1/2,1-3/(2d)\bigr),&d>2.
 \end{cases} \tag{15}
$$

At $d=2$ the critical Hausdorff measure is infinite there. For example, decimal $S_2$ has dimension $1/4$ on $(1/12,1/11)$, since $11$ is a palindrome, and is empty on $(1/13,1/12)$. These Hausdorff results are Paper 19, Theorem 1.3 and §4. For $d>2$ the $O(N^{1/2})$ index count and the suffix estimate give the physical Fourier upper bound $\dim_F S_d\le1/d$. It is strictly smaller than (15) for $d>5/2$.

**Allowed intervals and the upper estimates.** A palindromic $L$-digit integer is determined by its first $\lceil L/2\rceil$ digits. There is one $n/N$ in each corresponding cylinder of length $M^{-1}$, where $M=b^{\lceil L/2\rceil}\asymp N^{1/2}$. For $d>2$, the $O(M)$ prefix intervals of width $O(N^{-1})$ give upper dimension $1/2$. The $O(Mq/N)$ legal cells of width $O(N^{-d})$ give $1-3/(2d)$. At $d=2$, there are $O(M)$ legal cells of width $O(N^{-2})$, giving dimension at most $1/4$.

If $1<d<2$, number the letters of the repeating block from $0$ to $s-1$. With $r=L\bmod s$, the reflection of the length-$L$ word is induced on the block by $i\mapsto(r-1-i)\bmod s$. This reverses separately the first $r$ and the last $s-r$ letters. Thus each part is a palindrome, and the first may be empty. There are $\lceil r/2\rceil+\lceil(s-r)/2\rceil=s/2+O(1)$ free letters, with the first required to be nonzero. The resulting $O(q^{1/2})$ legal cells of width $O(N^{-d})$ give the upper bound $D/(2d)$.

When $K$ is an integer, the prefix interval gives $n/q^K=g^{-K}+O(N^{-1})$ and $L=Ks+l$ with bounded $l$. For a fixed $g<1$ with $g^{-K}$ nonintegral, eventually $v=\lfloor g^{-K}\rfloor=\lfloor n/q^K\rfloor$ and $l=\ell_b(v)$. At $K\ge2$, the first palindrome in the split block just described has length $r=l$ and spells $v$. At $K=1$, the congruence (4) identifies the last $l$ digits of $n$ with the first $l$, a condition equivalent to $v$ being palindromic for palindromic $n$. Both cases give the open bands in (14). At a reciprocal endpoint $g=v^{-1/K}$ for an integer $v\ge1$, the prefix inequalities give $n=vq^K+j$ with $0\le j=O(1)$. Indeed $n\ge vq^K$ and $n<vq^K(1+1/n)^K$. For large $s$, $L=Ks+\ell_b(v)$ and the first $L-s$ digits represent $vq^{K-1}$, whereas the last $L-s$ digits represent $j$. For $K\ge2$ these differ. For $K=1$ the prefix inequality forces $j<vq/n\le1$, hence $j=0$ and they differ again. This excludes every reciprocal endpoint at large levels.

For an allowed band with $g<1$, the limiting map $x\mapsto (b^l x)^{-1/K}$ in (5) sends the input cylinder $[v/b^l,(v+1)/b^l]$ onto the closure of that band. This lets us choose a working interval inside every open subinterval of the band.

**Quadratic lower bound.** On an allowed working interval with $q<N$, a fixed initial block $v$ meets (4) for every palindrome in its input cylinder. On working intervals with $g>1$ one has $q\ge N$ at large levels and can take the cell $j=0$ at each palindrome. The half-word cylinders give one center per interval of input width $M^{-1}$ up to displacement $O(N^{-1})$ after applying $f_N$. A fixed stride yields gaps comparable to $M^{-1}$. The enlarged radii of order $N^{-1/2}$ give the local covering argument used for (2), now at exponent $1/4$. Mass transference gives infinite critical measure.

**Lower bound above two.** At each palindrome, put mass $|f_N'(n/N)|/M$ evenly over the $q/N$ legal cells, using smooth probability bumps in their middle halves, with density $O(N^d)$ before weighting. Multiply the resulting density by a preceding smooth probability density $\psi$ compactly supported in the working interval, to obtain $\nu_N$. Each cell lies within $O(N^{-1})$ of $f_N(n/N)$, so the half-word Riemann sum followed by change of variable gives $\nu_N\Rightarrow\psi(g)\,dg$.

For a ball of radius $v$ the following bounds hold uniformly in its center, up to constants depending on $\psi$.

| Radius $v$ | Upper bound on the mass |
| --- | --- |
| $M^{-1}\le v\le1$ | $v$ |
| $N^{-1}\le v<M^{-1}$ | $M^{-1}$ |
| $N^{1-d}\le v<N^{-1}$ | $M^{-1}Nv$ |
| $N^{-d}\le v<N^{1-d}$ | $M^{-1}N^{2-d}$ |
| $0<v<N^{-d}$ | $M^{-1}N^2v$ |

For $v\ge N^{-1}$ the ball meets at most $O(1+Mv)$ prefix intervals by the half-word cylinders and the derivative bound. Below that radius the number of prefix intervals is bounded, the cell spacing is $\asymp N^{1-d}$, and the mass and density of each cell are $O(M^{-1}N^{2-d})$ and $O(M^{-1}N^2)$. For $0<t<\min(1/2,1-3/(2d))$, integrate the bounds against $t v^{-1-t}\,dv$ for $0<v<\epsilon$, including the boundary term $\epsilon^{-t}\nu_N(B(x,\epsilon))$. The potential from distances below $\epsilon$ is

$$
 O_{\psi,t}\bigl(\epsilon^{1-t}+N^{t-1/2}+N^{dt+3/2-d}\bigr)
$$

uniformly in the center for fixed $\epsilon>0$ and large $N$.

**Lower bound below two.** Use the two palindromic parts of the repeating block. When $K$ is nonintegral, both lengths grow proportionally to $s$ on the working levels. If $K$ is an integer and $g<1$ on an allowed band, fix the initial part to be the palindrome $v$ of length $l$, while the other part grows without bound. Above $1$ use $l\le0$ in (5). Then $l=0$ gives one long palindrome and $l<0$ gives a long first part and a second of fixed length $-l$. Select the free letters independently and uniformly, with a nonzero first letter and with the prescribed prefix fixed where required. Each fixed initial word eventually has the same probability as under the uniform law on the input interval $C_0$. Here $C_0$ is $[1/b,1]$ or the cylinder for the prescribed prefix. This follows because the first half of a long palindromic part consists of free letters. Consequently the normalized blocks $w/q$ converge in distribution to that uniform law. A prescribed word of length $k\le s$ has probability $O(b^{-k/2})$ uniformly, since each free letter occurs at most twice and the number of fixed letters is bounded.

Place the block probabilities on smooth bumps in the corresponding legal cells, and weight each bump by $|C_0|\,|f_N'(n/N)|$ and by $\psi(g)$ at its multiplier. Since $n/N=w/q+O(1/q)$ and the cell lies within $O(N^{-1})$ of its prefix endpoint, the input law and change of variable again give $\nu_N\Rightarrow\psi(g)\,dg$. The ball masses for $q^{-1}\le v\le1$ are $O(v^{1/2})$ by the probability bound on initial words. Indeed the inverse image of a ball under the limiting input maps up to $O(q^{-1})$ displacement can be covered by a bounded number of radix cylinders of length comparable to $v$. For $N^{-d}\le v<q^{-1}$ the separation of the blocks bounds the mass by $O(q^{-1/2})$. At $v<N^{-d}$ the density gives $O(q^{-1/2}N^dv)$. Integration as above bounds the potential at distances below $\epsilon$ by $O_{\psi,t}(\epsilon^{1/2-t}+N^{dt-D/2})$ for $t<D/(2d)$.

In both energy arguments the last terms tend to zero at the indicated $t$. Weak convergence for the bounded continuous kernel $\max(\epsilon,|g-g'|)^{-t}$, followed by $\epsilon\downarrow0$, gives convergence of the full $t$-energies to $I_t(\psi(g)\,dg)$. This remains true after normalizing, as the masses tend to one. Iterate with increasing levels and energy increments at most $2^{-j}$ at step $j$. The supports are nested inside the legal cells, hence the weak limit is carried by $S_d$, with finite $t$-energy by lower semicontinuity. The energy bound on dimension gives (15) by taking $t$ up to the upper bounds.

## Radix-exponential multipliers

For $a,c>0$ and any infinite $\mathcal L\subseteq\mathbb N$, the set $F_{a,c}(\mathcal L)$ has Hausdorff dimension one locally on $(0,\infty)$, Lebesgue measure zero and Fourier dimension zero. Its logarithmic Fourier decay obeys an exact series test. Put

$$
 \gamma=\min(1,1/a),\qquad
 W_\lambda(T)=\bigl(\log(2+T)\bigr)^\gamma
               \bigl(\log\log(e^e+T)\bigr)^\lambda .
$$

For any real $\lambda$, there exists locally a nonzero compactly supported positive measure on $F_{a,c}(\mathcal L)$ with $|\widehat\mu(\xi)|\ll W_\lambda(|\xi|)^{-1}$ if and only if

$$
 \begin{cases}
 \displaystyle\sum_{L\in\mathcal L}L^{-1-\lambda}=\infty,&0<a\le1,\\[3pt]
 \displaystyle\sum_{L\in\mathcal L}L^{-\lambda}=\infty,&a>1.
 \end{cases} \tag{16}
$$

In the convergence cases, every finite positive measure with that decay gives the set mass zero. For all lengths the largest permissible $\lambda$ is $0$ when $a\le1$ and $1$ when $a>1$. Both are attained. For example, with lengths $\mathcal L=\{2^j:j\ge1\}$ these endpoints become $-1$ and $0$, respectively, and are again attained. For any infinite length set, the supremum of the first logarithmic exponent alone is $\gamma$. At that exponent with $\lambda=0$, existence for $a\le1$ is equivalent to divergence of the harmonic subseries on $\mathcal L$. For $a>1$ it holds on every infinite length set.

For $a=1$ and integral $c\ge1$, Paper 19, Theorem 1.4 and §6, gives an earlier Hausdorff measure law for the gauge $r\log(1/r)(\log\log(1/r))^{-\lambda}$. Its divergence condition is $\sum_{L\in\mathcal L}\min(1,L^{-\lambda})=\infty$. The series in (16) controls decay of the Fourier transform in the multiplier coordinate.

### Exact cells at exponential scales

Fix an integer $h$ and write $g=b^h x$ with $1\le x<b$. Set $m(n)=\lfloor cn^a\rfloor$ and $A_n=b^{m(n)+h}$. At large $L$ the output has $m(n)+h+1\ge L$ digits. Its first $L$ digits give the integer $\lfloor Nx/b\rfloor$, using the terminating expansion at radix rationals. Thus $n=\lfloor Nx/b\rfloor$ is the unique candidate. Its cylinder and the suffix period there are

$$
 J_n=[bn/N,b(n+1)/N),\qquad P_n=N/A_n.
$$

Both endpoints of $J_n$ are multiples of $P_n$ for large $L$, because $m(n)+h+1-2L\to\infty$ uniformly. Each full period in $J_n$ contains exactly one legal cell

$$
 [(jN+n)/A_n,\ (jN+n+1)/A_n). \tag{17}
$$

The total level length is $(b-1)/N$. Its sum over all lengths is finite, giving nullity. Balls of radii $1/(4A_n)$ centered in the legal cells stay inside the cells. For any $0<t<1$ their $t$-power radii exceed $2P_n$ for all sufficiently large $L$, uniformly in $n$, since $A_n$ grows exponentially in $N^a$. The enlarged balls cover the decade at those levels. Mass transference along any infinite set of lengths gives infinite $t$-dimensional measure on every subinterval of the decade, hence dimension one. Dilation by $b^h$ preserves dimension and the decay exponents.

### Fourier obstructions

Choose a fixed $\alpha>0$ small enough that $A_n/N\ge2\exp(2\alpha N^a)$ uniformly for large $L$. First suppose $a>1$. Majorize each prefix cylinder by a smooth cutoff of width $C/N$, of bounded overlap over $n$. On every legal cell, $\|(A_n/N)x-n/N\|\le1/N$. Apply the translated arc majorant and (6) at its harmonics. The total cost of the constant terms is $O_\mu(N^{-1})$. The nonzero frequencies have absolute value at least $A_n/N$ and their coefficients have bounded absolute sum for each $n$. Thus their total cost is

$$
 O_\mu\left(N\left\{U_\mu(\exp(\alpha N^a))+e^{-\alpha N^a}\right\}\right). \tag{18}
$$

For $0<a\le1$, group adjacent indices into blocks of $M=\lfloor\eta L N^{1-a}\rfloor$ indices, allowing a shorter last block, with a small fixed $\eta>0$. Let $n_*$ be the largest index in a block. By the mean value theorem and the floor error,

$$
 0\le m(n_*)-m(n)\le C_{a,b,c}M N^{a-1}+1.
$$

Choose $\eta$ sufficiently small that $b^{m(n_*)-m(n)}\le N^{a/8}$ for large $L$. The pigeonhole principle gives an integer $1\le k\le\lfloor N^{a/2}\rfloor$ with $\|kn_*/N\|\le 2N^{-a/2}$. Every hit in the block satisfies $A_nx=jN+n+z$ for $0\le z<1$. Since $A_{n_*}/A_n$ is an integer, at the common frequency $\xi_*=kA_{n_*}/N$ one has

$$
 \|\xi_*x\|\le N^{a/8}\bigl(2N^{-a/2}+k(M+1)/N\bigr)
                   \le N^{-a/4} \tag{19}
$$

for all large $L$. Indeed the middle bound is $O((1+L)N^{-3a/8})$. Use one cutoff of width comparable to $M/N$ for each block, also for the shorter last block, so their overlap is bounded. Apply one arc test of radius $N^{-a/4}$ at the block frequency. The total contribution at mode zero is $O_\mu(N^{-a/4})$. The number of blocks is $O(N^a/L)$, so by (6) the other modes cost

$$
 O_\mu\left(\frac{N^a}{L}\left\{U_\mu(\exp(\alpha N^a))+e^{-\alpha N^a}\right\}\right). \tag{20}
$$

The weight $W_\lambda$ is eventually increasing. Under its decay bound, $U_\mu(\exp(\alpha N^a))\ll N^{-a\gamma}L^{-\lambda}$. Substitution in (18) or (20) gives exactly the summable level bounds in the convergence cases of (16). The constant terms and exponential errors sum as well. Borel–Cantelli proves zero mass. Power decay, or first logarithmic exponent greater than $\gamma$, also gives summability over all lengths. The same argument applies on each open decade after the fixed dilation. The decade endpoints have zero mass under a transform tending to zero. Indeed averaging $e(\xi x_0)\widehat\mu(\xi)$ over $[-R,R]$ and sending $R\to\infty$ recovers the atom at $x_0$ by bounded convergence, while decay makes this average tend to zero.

### Measures at the logarithmic endpoints

Start within a compact subinterval of an open decade in the $x$ coordinate. Fix a smooth probability density $\rho$ compactly supported in $(1/4,3/4)$. Given a preceding smooth nonnegative density $\psi$, use the following density on each $J_n$ at level $L$:

$$
 W_n(x)=N\sum_{j\in\mathbb Z}\rho(A_n x-jN-n),\qquad
 d\nu_L(x)=\psi(x)W_n(x)\,dx. \tag{21}
$$

On each full period the mean is one. On $J_n$ the bumps vanish near both endpoints, so the assembled density is smooth and compactly supported inside the old support and the legal cells. Write $D_L(\xi)=\widehat\nu_L(\xi)-\widehat\psi(\xi)$. The contribution of $J_n$ satisfies, for $\xi\ne0$,

$$
 |D_{L,n}(\xi)|\ll_\psi |J_n|
       \min\left(1,\frac{(1+|\xi|)N}{A_n},\frac{A_n+N}{|\xi|}\right). \tag{22}
$$

The first bound uses positivity and the exact mean. For the second, subtract the value of $\psi(x)e(-\xi x)$ at the left endpoint of each period and use its derivative bound $O_\psi(1+|\xi|)$. This also gives the low-frequency estimate at $\xi=0$. For the third, integrate by parts. Each bump in $W_n$ has variation $O(N)$, giving total variation $O(|J_n|A_n)$. The endpoints of the unweighted integral contribute $O_\psi(1/|\xi|)$, which is $O_\psi(|J_n|N/|\xi|)$ since $|J_n|=b/N$.

Choose a fixed $A>\alpha$ large enough that $A_n\le\exp(A N^a/3)$ at all large levels. For $|\xi|\le\exp(\alpha N^a)$, (22) and the lower bound on $A_n/N$ give an exponentially small error in $N^a$. For $|\xi|\ge\exp(A N^a)$, (22) gives $O_\psi(|\xi|^{-1/2})$. In the intervening band, split the indices according to whether $A_n<|\xi|N^{-4}$, $A_n>|\xi|N^4$, or neither. The two outer groups together cost $O_\psi(N^{-3})$ by (22). The middle range restricts $m(n)$ to an interval of width $O(L)$. On $[N/b,N]$ the derivative of $cn^a$ is comparable to $N^{a-1}$, and taking floors enlarges the interval by at most two. There are $O(1+L N^{1-a})$ such indices, so the total bound is

$$
 |D_L(\xi)|\ll_\psi
 \begin{cases}
 L/N^a,&0<a\le1,\\
 1/N,&a>1,
 \end{cases}
 \qquad \alpha N^a\le\log|\xi|\le A N^a. \tag{23}
$$

At each frequency only boundedly many length bands in (23) can be active, since $N^a=b^{aL}$. The bound after multiplication by $W_\lambda$ on the active band is $O_\psi(B_L)$, where $B_L=L^{1+\lambda}$ for $a\le1$ and $B_L=L^\lambda$ for $a>1$. Outside its band the weighted error tends uniformly to zero as $L\to\infty$ by the two outer estimates.

In a finite group of allowed lengths beyond a chosen minimum, form all the measures (21) from the same preceding density. Average them with weights $w_L=1/(ZB_L)$, where $Z=\sum_L 1/B_L$ over the group. At each frequency the active lengths cost $O_\psi(1/Z)$ in the weighted norm, and the inactive lengths together cost at most the largest outside-band error in the group. Divergence in (16) lets us start arbitrarily late and still take $Z$ arbitrarily large. Thus each smooth density can be replaced inside its support by a smooth density supported in the legal cells of that group, with arbitrarily small weighted Fourier error. For a first logarithmic exponent strictly below $\gamma$, (23) already gives a weighted error tending to zero at each single level. The active bound then has the extra factor $N^{-a(\gamma-\gamma')}$ for first exponent $\gamma'<\gamma$.

Repeat the replacement with disjoint increasing groups, starting with a smooth probability density and making the weighted errors summable with total change less than $1/2$ at frequency zero. A weak subsequential limit has positive mass and the stated Fourier decay by telescoping. Its compact support is contained in the legal cells of each group, giving infinitely many distinct hit lengths from $\mathcal L$. Dilation transfers the construction to $g$, and every positive open interval contains a smaller interval within an open decade. This proves (16), including the attained endpoints.

## Finite checks

The following counts come from running `check_fourier_grids.py` with `python3 -B`. The Taylor and resonance probes use binary floating point. The bounds used in the proofs are uniform analytic estimates.

| Check | Cases |
| --- | ---: |
| Repeated-block input and output identities, including both partial-block seams | 6,073 |
| Literal outputs tested for joint membership | 19,960 |
| Palindromic-index joint hits in those tests | 174 |
| Exact rational comparisons of dimension bounds | 5 |
| Inverse-coordinate Taylor endpoint probes | 351 |
| Cubic two-frequency resonance probes | 27,693 |
| Exact radix-exponential residue tests | 1,084 |
| Exact bounds at common frequencies for linear and sublinear scales | 108 |

The repeated-block cases use bases $2,3,5$, block lengths $1\le s\le4$ and $s<L\le3s+1$. The direct word tests use bases $2,3,4$ and lengths $1\le L\le3$, testing all outputs in each prefix interval for $1\le s\le L+1$. The exponential checks compare (17) with literal words at rational points in the cells and verify the level masses. The tests also verify finite geometric-series bounds, consecutive-band overlap and the normalization of the weights $w_L$.

[Repository](https://github.com/NikitaMGrimm/math)
