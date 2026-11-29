# Bernoulli denominators at the beginning of Bernoulli numerators

Use the Bernoulli convention $z/(e^z-1)=\sum_{m\ge0}B_m z^m/m!$, so $B_1=-1/2$. For positive integer ranks $n$, write $|B_{2n}|=N_n/D_n$ in lowest terms. Fix an integer radix $b\ge2$ and a real multiplier $g>0$. A hit means that the full ordinary base-$b$ word of $D_n$ is a prefix of the word of $\lfloor gN_n\rfloor$. A nonpositive output gives no hit. [NIST DLMF, (24.2.1)](https://dlmf.nist.gov/24.2#E1)

The single-hit ranks have positive natural density, independent of $g$. Adjacent pairs of hits have no natural density for any $g$. Their normalized count has a continuous, nonconstant periodic profile in $2\log_b(X/\pi)$. The same conclusion holds for simultaneous hits at any fixed choice of two or more distinct shifts.

## Exact phase and counting law

The prefix condition for an integer output is equivalent to $D_n b^j\le gN_n<(D_n+1)b^j$ for some integer $j\ge0$, because both endpoints are integers. Write

$$
s_n=\log_b(g|B_{2n}|),\qquad
\ell(d)=\log_b(1+1/d),\qquad I_d=[0,\ell(d)).
$$

Dividing by $D_n$ gives the exact condition

$$
s_n\ge0,\qquad \{s_n\}\in I_{D_n}.
\tag{1}
$$

Indeed the logarithmic interval at exponent $j$ is $[j,j+\ell(D_n))$, with $\ell(D_n)<1$. Equality at its left endpoint gives a hit. Equality at its right endpoint gives a miss.

Let $\delta_d$ be the natural density of $D_n=d$. Then the single-hit density is

$$
\sum_d \delta_d\,\ell(d)>0.
\tag{2}
$$

For any fixed tuple of integer shifts $\boldsymbol h=(h_0,\ldots,h_{r-1})$ with $0=h_0<h_1<\cdots<h_{r-1}$, let $\delta_{\boldsymbol d}$ be the natural density of $(D_{n+h_i})_{0\le i<r}=\boldsymbol d$. These densities have total mass one. Define the one-periodic functions

$$
H_{\boldsymbol h}(z)
=\sum_{\boldsymbol d}\delta_{\boldsymbol d}
   \left|\bigcap_{i=0}^{r-1} (I_{d_i}-h_i z)\right|,
\qquad
F_{\boldsymbol h}(z)=\int_0^1 H_{\boldsymbol h}(z+2\log_b t)\,dt .
\tag{3}
$$

The intersections and the normalized length $|\cdot|$ are on the circle $\mathbb R/\mathbb Z$. For $r=2$ and shifts $0,1$, the overlap in (3) is $|I_{d_0}\cap(I_{d_1}-z)|$. The shifts $0,h$ give the law for any fixed gap $h\ge1$, and the shifts $0,\ldots,r-1$ give the law for a consecutive run of any fixed length $r$.

If $C_{\boldsymbol h}(X)$ counts $1\le n\le X$ with hits at all $n+h_i$, then

$$
\frac{C_{\boldsymbol h}(X)}{X}
=F_{\boldsymbol h}\big(2\log_b(X/\pi)\big)+o(1).
\tag{4}
$$

Requiring the last shifted rank to be at most $X$ changes this count by $O_{\boldsymbol h}(1)$. For $r\ge2$, $F_{\boldsymbol h}$ is nonconstant and the accumulation points in (4) form the nondegenerate closed interval $[\min F_{\boldsymbol h},\max F_{\boldsymbol h}]$. The functions and the error assertion concern each fixed radix, multiplier and shift tuple.

## Distribution of the denominators

Von Staudt–Clausen gives

$$
D_n=\prod_{\substack{p\ \mathrm{prime}\\p-1\mid 2n}}p.
\tag{5}
$$

In particular $6\mid D_n$. For a real cutoff $y\ge3$, retain only primes $p\le y$ in (5) to obtain $D_n^{(y)}$. This is periodic in $n$ with period dividing $\operatorname{lcm}_{p\le y}(p-1)$, with the least common multiple over primes. Erdős and Wagstaff's shifted-prime tail theorem says that the upper density of integers divisible by some $p-1$ with prime $p>y$ tends to zero as $y\to\infty$. Apply this to the even integers $2n$ through $2X$, which bounds the upper density for $n$ by twice the one for all integers. Thus the set where $D_n^{(y)}\ne D_n$ has upper density at most some $\eta(y)\to0$. Translating by finitely many fixed shifts and taking a union bounds the upper density of disagreement for an $r$-tuple by $r\eta(y)$. [NIST DLMF, (24.10.1)](https://dlmf.nist.gov/24.10#E1), [Erdős and Wagstaff, *The fractional parts of the Bernoulli numbers*, Theorem 2](https://users.renyi.hu/~p_erdos/1980-45.pdf)

Average the truncated tuples over a full period. For cutoffs $y'\ge y$, the two laws can be compared on a common period, and their $\ell^1$ distance is at most $2r\eta(y)$ by the disagreement bound. They converge in $\ell^1$ to a probability law on tuples. For ranks up to $X$ the empirical distribution of the actual tuple is within twice the observed disagreement fraction of the empirical truncated law. At fixed $y$ the latter tends to the periodic law. First taking $X\to\infty$ and then $y\to\infty$ gives the natural densities and their total mass one, including the one-coordinate law. For the arithmetic distribution of individual denominators, see also Erdős and Wagstaff, Theorem 3, and the work of Pomerance and Wagstaff. [Erdős and Wagstaff](https://users.renyi.hu/~p_erdos/1980-45.pdf), [Pomerance and Wagstaff, *The denominators of the Bernoulli numbers*](https://math.dartmouth.edu/~carlp/pomwag060121.pdf)

## Equidistribution of the factorial phase

Euler's evaluation gives

$$
|B_{2n}|=\frac{2(2n)!\,\zeta(2n)}{(2\pi)^{2n}}.
\tag{6}
$$

Here $\ln\zeta(2n)=O(2^{-2n})$, since $\sum_{m\ge2}m^{-2n}$ is bounded by its first term plus $\int_2^\infty x^{-2n}\,dx$. Stirling's formula yields $s_n=P(n)+O_b(1/n)$, where

$$
P(x)=
\frac{(2x+1/2)\ln(2x)-2x-2x\ln(2\pi)+c_g}{\ln b}
$$

with $c_g=\ln(2g)+\tfrac12\ln(2\pi)$. In particular $s_n\to\infty$, so the first condition in (1) is automatic for large $n$. [NIST DLMF, (25.6.2)](https://dlmf.nist.gov/25.6#E2)

Fix a progression $n\equiv c\bmod q$ and a relative interval $uX<n\le vX$ with $0<u<v\le1$. For any fixed nonzero integer Fourier mode $m$, use the phase $mP(c+qx)$ in the progression variable $x$. Since

$$
P''(x)=\frac{2/x-1/(2x^2)}{\ln b},
$$

the phase has second derivative of constant sign and magnitude comparable to $1/X$ throughout the summation interval. The second derivative test bounds the corresponding exponential sum by $O_{b,m,q,u,v}(\sqrt X)$. The phase error $O_b(1/n)$ costs $O_{b,m,u,v}(1)$ in this sum. Weyl's criterion gives equidistribution modulo one on every such relative interval in the progression. [Robert, *On van der Corput's k-th derivative test for exponential sums*, Theorem 1](https://perso.univ-st-etienne.fr/rool6510/robert-2015-indag.pdf)

For any fixed integer $h\ge0$, subtract (6) in logarithms to obtain

$$
s_{n+h}-s_n
=2h\log_b(n/\pi)+O_{b,h}(1/n).
\tag{7}
$$

The factorial ratio contributes the sum of $\ln(2n+j)$ for $1\le j\le2h$, each equal to $\ln(2n)+O_h(1/n)$. The factor $(2\pi)^{-2h}$ supplies the remaining main term, and the $\zeta$ terms are exponentially small. The multiplier cancels from the displacement.

## Proof of the cutoff profile

For a single hit, fix $y$ and use $D_n^{(y)}$ in its arc test (1). On each residue class of the truncation period the arc is fixed. For $n$ between $\epsilon X$ and $X$, the phase is equidistributed there, giving the arc length as the limiting hit fraction on that residue class. The ranks below $\epsilon X$ contribute at most $\epsilon X+O(1)$, and the discrepancy for replacing $D_n^{(y)}$ by $D_n$ has upper density at most $\eta(y)$. Taking $\epsilon\to0$ and $y\to\infty$ proves (2). Each $\ell(d)$ is positive, so the sum is positive because the law has total mass one.

For the shift tuple, take a sequence of cutoffs such that $z_X=2\log_b(X/\pi)$ converges modulo one to $z$. With $t=n/X\in[\epsilon,1]$, equation (7) gives uniformly along this sequence

$$
s_{n+h_i}-s_n
=h_i(z_X+2\log_b t)+O_{b,\boldsymbol h,\epsilon}(1/X).
$$

Work first at fixed $y$. On each residue class of the truncation period the tuple of arcs is constant. Partition $[\epsilon,1]$ into finitely many subintervals and use the displacement at the left endpoint of each subinterval, with $z$ in place of $z_X$. The change in the displacement modulo one is bounded by the modulus of continuity of $2h_i\log_b t$ on the mesh, plus $o(1)$. Each shifted membership can change only when $\{s_n\}$ lies within this bound of a translated endpoint. The union of the endpoint neighborhoods has length at most four times the displacement bound per arc. This works for half-open arcs even at wraparound and coincident endpoints.

Equidistribution on each mesh interval and residue class now counts the fixed intersections by their lengths and controls the endpoint errors. Let the mesh tend to zero at fixed $\epsilon,y$, giving the integral of the truncated version of $H_{\boldsymbol h}(z+2\log_b t)$ over $[\epsilon,1]$. The ranks below $\epsilon X$ cost at most $\epsilon X+O(1)$. Removing the truncation costs at most $r\eta(y)$ in upper density, and the $\ell^1$ convergence of the denominator laws gives uniform convergence of their overlap averages. Let $\epsilon\to0$ and $y\to\infty$ to obtain $F_{\boldsymbol h}(z)$ along this sequence. Translations of each fixed arc change its indicator in $L^1$ by at most twice the translation distance, so $H_{\boldsymbol h}$ and $F_{\boldsymbol h}$ are continuous. Compactness of the phase circle upgrades the subsequence statement to (4) for all cutoffs.

Every arc is contained in $[0,\log_2(7/6))\subset[0,1/4)$, since $(7/6)^4<2$. Thus $H_{\boldsymbol h}(0)>0$, because the intersection at zero has positive length for every tuple. If $h_i>0$, the overlap vanishes on an open neighborhood of $z=1/(2h_i)$, where the arc from shift $h_i$ is close to a half-circle away from the anchor arc. Consequently $H_{\boldsymbol h}$ is nonconstant for $r\ge2$.

With $a=(\ln b)/2$, the substitution $w=-2\log_b t$ gives

$$
F_{\boldsymbol h}(z)=\int_0^\infty a e^{-aw}H_{\boldsymbol h}(z-w)\,dw,\qquad
F_{\boldsymbol h}'(z)=a\big(H_{\boldsymbol h}(z)-F_{\boldsymbol h}(z)\big).
\tag{8}
$$

The derivative follows by writing the integral from $-\infty$ to $z$ with kernel $a e^{-a(z-u)}$ and using continuity of $H_{\boldsymbol h}$. Equivalently, with Fourier convention $\widehat H(m)=\int_0^1 H(z)e^{-2\pi i m z}\,dz$, integration in (8) gives

$$
\widehat F_{\boldsymbol h}(m)=
\frac{a}{a+2\pi i m}\,\widehat H_{\boldsymbol h}(m),\qquad m\in\mathbb Z.
$$

A constant $F_{\boldsymbol h}$ would force constant $H_{\boldsymbol h}$ by (8). Along integer cutoffs $X$, the phase $z_X$ increases without bound with increments tending to zero, so every point of the circle is approached by a subsequence. The continuous image of the circle under $F_{\boldsymbol h}$ is the closed interval in (4), proving the claim about accumulation points.

## Exact examples and finite checks

The following are literal counts among the ranks $1\le n\le180$. In the pair column both ranks are at most 180.

| Radix $b$ | Multiplier $g$ | Singles | Adjacent pairs |
| ---: | ---: | ---: | ---: |
| 2 | $1$ | 9 | 0 |
| 2 | $3/2$ | 6 | 0 |
| 3 | $1$ | 5 | 0 |
| 3 | $3/2$ | 2 | 0 |
| 10 | $1$ | 2 | 0 |
| 10 | $3/2$ | 3 | 0 |

For each actual adjacent pair below, take the anchor rank $j$ and the unique integer $a$ for which $g=b^a/|B_{2j}|\in[1,b)$. At rank $i$ and suffix exponent $k_i\in\mathbb Z_{\ge0}$, put $E_i=D_i(g|B_{2i}|/b^{k_i}-1)$. The word hits at this exponent exactly when $0\le E_i<1$. The table gives equality at the anchor and rational bounds at the other rank.

| $b$ | Pair begins at $n$ | $(j,a)$ | Exact multiplier $g$ | $(k_n,k_{n+1})$ | $10^4 E_n$ | $10^4 E_{n+1}$ |
| ---: | ---: | --- | --- | --- | --- | --- |
| 2 | 12 | $(12,17)$ | $357826560/236364091$ | $(17,21)$ | $0$ | $(1742,1743)$ |
| 3 | 16 | $(16,22)$ | $16004340400590/7709321041217$ | $(22,25)$ | $0$ | $(3156,3157)$ |
| 10 | 97 | $(98,210)$ | $10^{210}/\lvert B_{196}\rvert$ | $(207,210)$ | $(1975,1976)$ | $0$ |

These fractions and bounds can be reproduced from $B_0=1$ by the exact recurrence

$$
B_{2n}=\frac12-\frac{1}{2n+1}\sum_{j=0}^{n-1}
\binom{2n+1}{2j}B_{2j}.
$$

It follows by multiplying the generating series by $e^z-1$ and using $B_1=-1/2$ and $B_{2j+1}=0$ for $j\ge1$. Rational evaluation verifies (5) at 180 ranks and verifies the word comparison by both integer division and the phase inequalities. The lower boundary and the upper boundary in (1) are checked by testing the rational ratios $g|B_{2n}|=b^5$, $b^5(1+1/(2D_n))$ and $b^5(1+1/D_n)$. The truncated joint checks use full periods at prime cutoffs $3,5,11,23$ and the four phases $0,1/4,1/2,3/4$ in each of the three radices. At zero the overlap is the smaller of the two arc lengths. At the other three phases it vanishes because both arcs have length below $1/4$. The density constants and the cutoff profile are given by (2) and (3).

The OEIS records below index the signed numerators and the denominators over all Bernoulli indices, starting at zero. The counts here use the absolute numerators at positive even indices. [OEIS A027641](https://raw.githubusercontent.com/oeis/oeisdata/main/seq/A027/A027641.seq), [OEIS A027642](https://raw.githubusercontent.com/oeis/oeisdata/main/seq/A027/A027642.seq)

[Repository](https://github.com/nikitamgrimm/math)
