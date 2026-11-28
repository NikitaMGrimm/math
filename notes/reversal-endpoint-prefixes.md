# Full-length reversal prefixes of powers

Write $R_j$ for reversal of a width-$j$ base-$b$ word, allowing zero padding. Write $R_b$ for reversal at natural width. Call an $L$-digit $n$ a hit when $b\nmid n$, $R_L(n)\ne n$, and the leading $L$ digits of $n^d$ equal $R_L(n)$.

## Classification near the upper endpoint

Fix $b,d\ge2$ and let $N=b^L$. For
$$
 \kappa=\big(4 b d \tbinom{d}{2}\big)^{-1/3},
$$
every sufficiently large hit with $0<N-n\le\kappa N^{2/3}$ belongs to one of the following families. For each listed choice all sufficiently large integers $t$ give hits with $n=b^L-1-A b^t$ and $L=2t+a+s$, where $a=\ell_b(A)$ and $d=b^s$.

| Base | Exponent | Center $A$ |
| --- | --- | --- |
| 2 | 2 | 3 or 5 |
| 2 | 4 or 8 | 3 |
| $b\ge3$ | $b^s, s\ge1$ | A digit $A\in\{1,\ldots,b-1\}$ with $2b\le A^2<2db/(d-1)$ |

The last row for $s=1$ means $A^2-2b\in\{0,1,2\}$. For $s\ge2$ it means $b=2h^2$ and $A=2h$ for an integer $h\ge2$. In particular, squares in every base $b\ge3$ have a gap of at least a fixed positive multiple of $N^{2/3}$ from $N$ for all large hits. The first row recovers both parities in Paper 1, Proposition 7.1. [Paper 1](../preprints/self-prefix-seven-bases/self-prefix-seven-bases.tex#L2195)

**Proof.** Put $q=N-n$, $E=q-1$, and
$$
 H=N\big((1-q/N)^d-1+dq/N\big),\qquad K=\tbinom{d}{2}.
$$
For $q\le\kappa N^{2/3}$ and large $L$, $n^d$ has $dL$ digits. The leading $L$ digits are therefore $N-dq+\lfloor H\rfloor$. Since complementation by $N-1$ commutes with padded reversal, the hit condition gives
$$
 R_L(E)-dE=d-1-\lfloor H\rfloor.
\tag{1}
$$
Here $0\le H\le Kq^2/N$ by Taylor's formula. Both $E$ and $R_L(E)$ are at most $dq$. The case $E=0$ fails (1) for large $L$, so set $M=\max(E,R_L(E))\ge1$ and $j=\ell_b(M)$. Each padded reversal of a number with at most $j$ digits is a multiple of $b^{L-j}$. Thus both terms on the left of (1) are divisible by $b^{L-j}\ge N/(bdq)$. But
$$
 \frac{bdq}{N}\lvert d-1-\lfloor H\rfloor\rvert
 \le bd(d-1)q/N+bdKq^3/N^2\le o(1)+1/4.
$$
Consequently $R_L(E)=dE$ and $\lfloor H\rfloor=d-1$. Uniformly in this window $H\ge Kq^2/(2N)$ for large $L$, from the lower bound on the second derivative over $[1-q/N,1]$. In particular $q=O_{b,d}(\sqrt N)$.

Write $E=A b^t$ with $b\nmid A$, and put $s=L-2t-a$. Reversal gives $dA=b^s R_b(A)$. Both $A$ and $R_b(A)$ have $a$ digits, so $s\ge0$ and $s$ is the largest power exponent for which $b^s\mid dA$. As $H<d$, the lower bound for $H$ also gives
$$
 \frac{A R_b(A)}{b^a}=\frac{d A^2}{b^{a+s}}\le \frac{d q^2}{N}<\frac{4d}{d-1}.
$$
The left side is at least $b^{a-2}$, so there are only finitely many possible $A,s$ for $b,d$ fixed. For each such pair let $Q=b^t$ and $V=b^{a+s}$. Expand with $q=AQ+1$ and $N=VQ^2$ to obtain
$$
 H=K\frac{A^2}{V}
   +\frac{KA}{VQ}\left(2-\frac{d-2}{3}\frac{A^2}{V}\right)+O_{b,d,A}(Q^{-2}).
$$
The $1/Q$ coefficient is positive at both boundary values $KA^2/V=d-1$ and $KA^2/V=d$. Therefore the exact eventual test for $\lfloor H\rfloor=d-1$, after using $dA=b^s R_b(A)$, is
$$
 2\le \frac{A R_b(A)}{b^a}<\frac{2d}{d-1}.
\tag{2}
$$
Conversely each fixed $A,s$ satisfying this test and the reversal identity yields the claimed hit. For large $t$, $q=O(\sqrt N)$, (1) holds, and $R_L(n)=N-1-dE$ has full length and differs from $n=N-1-E$.

To solve (2), $b^{a-2}<4$ gives $a\le3$. A one-digit $A$ forces $d=b^s$ and the last row's inequality, with no solutions when $b=2$. For $a=2$, write $A=ub+v$. The quotient in (2) is $uv+(u^2+v^2)/b+uv/b^2$, so $uv\le3$. If $uv=1$, the lower bound requires $b=2$, and then $9/4<2d/(d-1)$ allows exactly $d=2,4,8$ because $d=2^s$. If $uv=2$, $d=b^s R_b(A)/A$ forces $s\ge1$ and $d-1\ge(b^2-1)/(2b+1)\ge2b^2/(5b+2)$ for $b\ge3$. The upper bound in (2) requires the strict reverse inequality. If $uv=3$, the quotient being below 4 forces $b\ge11$, and its being above 3 forces $d=2$. With $s=0$ the ratios of the two blocks $b+3,3b+1$ are either below 1 or above 2. With $s\ge1$ the multiplier exceeds $b/3>2$. For $a=3$, $b\le3$. In base 3 the quotient is at least 3, forcing $d=2$, and the outer digits must both be 1 since their product times 3 is a lower bound for the quotient. Every such block is a palindrome, which would give $d=3^s\ne2$. In base 2 the candidates are $5,7$, and only $5$ passes, with $d=2$.

Young graphs encode digit carries in the linear reverse-multiple equation $R_b(A)=kA$. The cutoff above reduces the power-prefix problem to a shifted version of that equation and the curvature test (2). [Sloane, *2178 And All That*](https://arxiv.org/abs/1307.0453), [Kendrick, *Young Graphs: 1089 et al.*](https://cs.uwaterloo.ca/journals/JIS/VOL18/Kendrick/ken1.pdf)

## Sharpness and further square families

The scale $N^{2/3}$ cannot be increased. In base 3, set $u=3^t$, $N=27u^3$, $E=9u^2+2u$, and $n=N-1-E$. For sufficiently large $t$ the two width-three blocks occupy disjoint places, so $R_L(E)=18u^2+u$. Directly,
$$
 \frac{(E+1)^2}{N}=3u+\frac43+\frac{22}{27u}+\frac4{27u^2}+\frac1{27u^3}.
$$
Its floor is $3u+1$, so $\lfloor n^2/N\rfloor=N-1-R_L(E)=R_L(n)$. This is nonpalindromic and $N-n=N^{2/3}+O(N^{1/3})$.

The same layout gives square hits in every base $19\le b\le36$. Take $u=b^t$, $N=b^2u^3$, $E=3bu^2+6u$, and $n=N-1-E$. The two width-two reversals give $R_L(E)=6bu^2+3u$. The quotient $(E+1)^2/N=9u+36/b+O(u^{-1})$ has a positive error and has floor $9u+1$ for large $t$, including $b=36$. Then $\lfloor n^2/N\rfloor=N-1-R_L(E)$, and the leading coefficient of $R_L(E)$ is twice that of $E$.

If $4\mid b$, every odd length $2t+1\ge3$ has a square hit. Put $u=b^t$, $n=(b/2)u^2+(b/2)u+b/4$. Then
$$
 \frac{n^2}{bu^2}=\underbrace{(b/4)u^2+(b/2)u+b/2}_{R_b(n)}+\frac{b}{4u}+\frac{b}{16u^2}.
$$
The remainder lies in $(0,1)$, and the outer digits $b/2,b/4$ are different.

If $b\equiv3\pmod4$ and $b\ge7$, every sufficiently large even length has a square hit. Set $u=b^m$, $N=b^2u^2$, and $D=(b+1)/4$. Use the word with a width-$m$ block $P=(u-1)/2$, followed by a width-two block $C$ and a width-$m$ block $Q=R_m(\lfloor u/4\rfloor)$. When $m$ is even choose the digits of $C$ as $(2D,D)$, and when $m$ is odd choose $(2D-2,3D-2)$. The repeated digit of $1/2$ is $(b-1)/2$. The repeating pair of $1/4$ is $((b-3)/4,(3b-1)/4)$, so $Q=(3u-3)/4$ for even $m$ and $(u-3)/4$ for odd $m$. Writing $J=3b/4+1$ and $\epsilon=(-1)^m$, the concatenations give
$$
 n=N/2+\epsilon Ju-3/4,
 \qquad R_L(n)=N/4+\epsilon Ju-1/2.
$$
In particular the reversed leading digit is nonzero and the two values are distinct for large $m$. Since $n^2/N-R_L(n)\to J^2/b^2-1/4\in(0,1)$, the square has the required prefix.

More generally **every exponent $d\ge2$ admits infinitely many bases** with hits at every sufficiently large odd length. Choose a sequence of integers $m\to\infty$ along which $C-\sqrt{2d}\,m\to0$ for $C=\lceil\sqrt{2d}\,m\rceil$. If the square root is integral the difference is zero, and otherwise density of irrational rotations gives such a sequence. Set $A=dm$ and $b=dA^{d-1}$. For $u=b^t$, the three isolated digits of $n=A u^2+C u+m$ reverse to those of $m u^2+C u+A$. The binomial expansion yields
$$
 \frac{n^d}{bu^{2d-2}}=m u^2+C u+m+\frac{d-1}{2A}C^2+O(u^{-1}).
$$
The constant term minus $A$ equals $(d-1)(C^2-2dm^2)/(2dm)$, nonnegative and tending to zero on the chosen sequence of $m$. The $O(u^{-1})$ contribution is positive. The outer digits $A,m$ are different and all three coefficients are below $b$ for large $m$, proving the assertion.

## Central binomial suffixes in every prime-power base

For any prime $p$ and $s\ge1$, put $M=p^s$ and $n=M^2-M$. Then
$$
 \binom{2n}{n}\equiv n\pmod{M^2}.
\tag{3}
$$
In particular in base $b=p^a$ the indices $n=b^{2t}-b^t$ are full suffixes for every $t\ge1$. In binary, none of these indices is a full prefix.

**Proof of (3).** The base-$p$ word for $n$ consists of $s$ digits $p-1$ followed by $s$ zeros. Doubling it has exactly $s$ carries, so Kummer's theorem gives $v_p\binom{2n}{n}=s$. The valuation also follows directly by summing the Legendre floor differences, which equal 1 for places $s+1,\ldots,2s$ and 0 elsewhere. [Granville, *Binomial Coefficients Modulo Prime Powers*](https://www.cecm.sfu.ca/organics/papers/granville/paper/binomial/html/node2.html)

Let $U(j)=j/p^{v_p(j)}$, $F(k)=\prod_{j=1}^k U(j)$, $G(k)=\prod_{1\le j\le k,\,p\nmid j}j$, and $T=M^2$. All quotients of $F$ below are taken in the units modulo $M$. For $c=1,2$ reflect the factors $U(cT-j)$ for $0\le j<cM$. At $j=0$, $U(cT)=U(cM)$. For $1\le j<cM\le pM$, $v_p(j)\le s$, so $U(cT-j)\equiv-U(j)\pmod M$. Thus
$$
 F(c(T-M))\equiv(-1)^{cM-1}F(cT)/F(cM)\pmod M.
$$
Let $P$ be the product of all units modulo $M$, so $P^2=1\pmod M$ by inversion. The identity $F(cp^j)=F(cp^{j-1})G(cp^j)$ and grouping into complete periods modulo $M$ show that $F(cT)/F(cM)$ is a product of the terms $P^{c p^{j-s}}$, for $s+1\le j\le2s$. For $c=2$ the ratio is 1, and for $c=1$ its square is 1. The reflection formula therefore gives $F(2n)/F(n)^2\equiv-1\pmod M$. This is the unit of the central binomial coefficient. Multiplying by $M$ proves (3).

**Binary prefix obstruction for this family.** Put $T=2^{2s}$ and $n=T-2^s$ for $s\ge2$. The elementary Wallis bounds give
$$
 \frac{1}{\sqrt{\pi(n+1)}}<\frac{\binom{2n}{n}}{4^n}<\frac{1}{\sqrt{\pi n}}.
$$
These follow by comparing the integrals of $\sin^{2n+1}x,\sin^{2n}x,\sin^{2n-1}x$ on $[0,\pi/2]$. Since $n\ge3T/4$ and $n+1<T$, the bounds imply
$$
 (n+1)2^{2n-3s-1}<\binom{2n}{n}<n2^{2n-3s}.
$$
For the lower inequality use $2(T/(n+1))^{3/2}/\sqrt\pi>1$, and for the upper use $(T/n)^{3/2}/\sqrt\pi<1$. These are the endpoints of consecutive binary prefix cylinders for $n$. For $s=1$, $n=2$ and the coefficient is 6, whose binary prefix of length two is `11`. Thus the explicit suffix family never gives a joint binary hit. The argument applies to the same indices in every radix $2^a$, since a base-$2^a$ full prefix would imply a binary full prefix with a suffix length divisible by $a$.

## Exact checks

- Enumerated all center blocks of at most three digits through base 64 and exponent 512 using the integer forms of $dA=b^sR_b(A)$ and (2). All 20 admissible triples matched the table and gave full reversal hits at $t=12$.
- Exhausted the upper-endpoint window using $4bd\binom{d}{2}q^3\le N^2$ for $2\le b,d\le12$, $L\ge6$ and $N\le8{,}000{,}000$. For 271,238 indices with nonzero terminal digits, the exact prefix test agreed with the table in both directions and found 22 hits.
- Checked 867 instances of the further reversal constructions directly by integer division and digit reversal. These included bases 19 through 36, multiples of four through base 100, bases congruent to three modulo four from 7 through 99, and three constructed radices per exponent from 2 through 50.
- Evaluated $\binom{2n}{n}$ exactly for 25 prime powers $M\le140$ from primes through 37. All passed (3), and the seven binary members all failed the full prefix test.
