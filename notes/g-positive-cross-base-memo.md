# The identity-output problem above multiplier one

This memo studies the condition

$$
 \lfloor g n\rfloor=T_h(n),
 \qquad
 T_h(n)=\sum_{i=0}^h e_iB^{h-i},
$$

where

$$
 n=(e_0e_1\ldots e_m)_a,
 \qquad a^m\le n<a^{m+1},
 \qquad 0\le h\le m.
$$

The multiplier satisfies $g>1$. All computations below use integer arithmetic.

## Exact criterion for every rational multiplier

Let $g=p/q>1$ be in lowest terms. Fix $m,h$, put

$$
 L=a^{m-h},
 \qquad
 w=\left\lfloor\frac nL\right\rfloor,
 \qquad
 a^h\le w<a^{h+1}.
$$

The integers in the prefix cylinder determined by $w$ are

$$
 n=wL+s,
 \qquad 0\le s<L.
$$

Let $\Phi_h(w)$ be the digit string $w$, read in base $B$. Thus

$$
 T_h(n)=\Phi_h(w)
$$

throughout this cylinder. Since $p>q$, the interval of integers $n$ satisfying

$$
 q\Phi_h(w)\le pn<q(\Phi_h(w)+1)
\tag{1}
$$

has length $q/p<1$. Consequently it contains at most one integer. Set

$$
 n_w=\left\lceil\frac{q\Phi_h(w)}p\right\rceil.
$$

Then the cylinder contains a hit exactly when

$$
 wL\le n_w<(w+1)L
\tag{2}
$$

and

$$
 pn_w<q(\Phi_h(w)+1).
\tag{3}
$$

This is an exact finite criterion for every rational $g>1$.

### The residue test and skipped unit cells

Let

$$
 r_w\equiv q\Phi_h(w)\pmod p,
 \qquad 0\le r_w<p.
$$

The right inequality (3) is equivalent to

$$
 r_w=0
 \quad\text{or}\quad
 r_w>p-q.
\tag{4}
$$

Indeed, when $r_w=0$, the candidate is the left endpoint of (1). When $r_w>0$,

$$
 pn_w=q\Phi_h(w)+p-r_w,
$$

so (3) is equivalent to $p-r_w<q$.

Thus the unit cell $[\Phi_h(w),\Phi_h(w)+1)$ has four possible outcomes.

* $r_w=0$ gives a left-endpoint hit $pn_w=q\Phi_h(w)$.
* $p-q<r_w<p$ gives an interior hit.
* $r_w=p-q$ lands at the excluded upper endpoint and is rejected.
* $1\le r_w<p-q$ skips the whole unit cell.

The cylinder condition (2) is an additional obstruction. An accepted arithmetic candidate still fails if it lies outside the input prefix cylinder.

For an integer multiplier $g=G$, (4) reduces to

$$
 G\mid\Phi_h(w),
 \qquad
 wL\le\frac{\Phi_h(w)}G<(w+1)L.
\tag{5}
$$

Every unit cell whose label is not divisible by $G$ is skipped before the digit-cylinder condition is considered. This is the precise point where the $g\le1$ crossing argument stops working. The values $gn$ are spaced by more than one, so a crossing can jump over the entire interval of width one.

## The family $g=B^j$

Let $j\ge1$. Since both sides are integers, a hit is equivalent to

$$
 B^j n=T_h(n).
$$

The case $h<j$ is impossible by size. For $h\ge j$, write $r=h-j$. Splitting off the last $j$ base-$B$ places gives

$$
 T_h(n)=B^jT_r(n)+R,
 \qquad 0\le R<B^j.
$$

The digits of $R$ are the $j$ base-$a$ digits immediately following the prefix of length $r+1$. Therefore

$$
 \boxed{
 B^j n=T_h(n)
 \iff
 T_r(n)=n
 \text{ and }
 e_{r+1}=\cdots=e_{r+j}=0.
 }
\tag{6}
$$

The multiplier $B^j$ gives a zero-filtered subset of the $g=1$ identity solutions. It is not obtained by translating the identity phase.

For $(a,B)=(3,10)$, (6) gives these exact hits

$$
 21=(210)_3,
 \qquad 10\cdot21=210,
$$

$$
 110=(11002)_3,
 \qquad 10\cdot110=1100,
$$

and

$$
 1112=(1112012)_3,
 \qquad 10\cdot1112=11120.
$$

## A complete dependent-radix family

The preceding reduction becomes a full classification when $B=a^\ell$.

### Theorem

Let $\ell\ge2$ and $s\ge1$, and set $B=a^\ell$ and $g=a^s$. A hit in block $m$ exists if and only if

$$
 m+s\equiv0\pmod \ell,
 \qquad
 m+s\le \ell m.
\tag{7}
$$

When (7) holds, every

$$
 n=d a^m,
 \qquad 1\le d<a,
$$

is a hit, at the unique prefix length

$$
 h=\frac{m+s}{\ell}.
\tag{8}
$$

There are no other hits. Hence the successful block exponents form one arithmetic progression with gap $\ell$, after the finite threshold

$$
 m\ge\left\lceil\frac{s}{\ell-1}\right\rceil.
$$

### Proof

The equality is exact because $a^s n$ and $T_h(n)$ are integers. In base $a$,

$$
 T_h(n)=\sum_{i=0}^h e_i a^{\ell(h-i)},
 \qquad
 a^s n=\sum_{i=0}^m e_i a^{m-i+s}.
$$

The highest exponents agree, so

$$
 \ell h=m+s.
\tag{9}
$$

At a base-$a$ position whose index from the left is $i$, the right side has digit $e_i$ at exponent $\ell h-i$. The left side has nonzero positions only at exponents $\ell h-\ell k$. Thus $e_i=0$ whenever $\ell\nmid i$. For $i=\ell k$, comparison at the same exponent gives

$$
 e_{\ell k}=e_k.
$$

Repeated division by $\ell$ takes every positive index to an index not divisible by $\ell$, so every $e_i$ with $i\ge1$ vanishes. Therefore $n=d a^m$ for $1\le d<a$. Conversely, such an $n$ has

$$
 T_h(n)=dB^h=d a^{\ell h}=d a^{m+s}=a^s n
$$

whenever (8) is an allowed prefix length. The condition $h\le m$ is exactly the second inequality in (7). $\square$

Taking $s=\ell j$ gives $g=B^j$. In that case the successful blocks are

$$
 m\equiv0\pmod\ell,
 \qquad
 m\ge\left\lceil\frac{\ell j}{\ell-1}\right\rceil,
$$

and the gap is exactly $\ell$.

This family also supplies infinitely many phase-endpoint hits. The usual phase is

$$
 t_m=m\log_B a+\log_B g=\frac{m+s}{\ell}.
$$

Every successful block in (7) has $t_m\in\mathbb Z$. Thus phase endpoint exceptions are not finite when the radices are multiplicatively dependent. All hits in this family are accepted left endpoints $gn=T_h(n)$.

If one considers only the monomial endpoint equation $g a^m=B^h$, rational $g$ and multiplicatively independent $a,B$ allow at most one solution. Two solutions would give $a^{m-m'}=B^{h-h'}$. This observation does not remove the residue skips in (4), and it does not apply to the dependent family above.

## Exact counterexamples to a universal three-gap law

Take

$$
 (a,B,g)=\left(2,3,\frac53\right).
$$

Applying (2)--(3) to every prefix cylinder gives, through block $m=15$,

$$
 \mathcal S\cap[0,15]=\{0,1,7,10,15\}.
$$

Exact witnesses are

$$
\begin{array}{c|c|c|c|c|c}
 m&n&[n]_2&h&T_h(n)&\lfloor5n/3\rfloor\\
 \hline
 0&1&1&0&1&1\\
 1&2&10&1&3&3\\
 7&153&10011001&5&255&255\\
 10&1531&10111111011&7&2551&2551\\
 15&36019&1000110010110011&10&60031&60031
\end{array}
$$

The successive gaps are

$$
 1,\ 6,\ 3,\ 5.
$$

Four distinct gap values already occur. The exact at-most-three assertion from the irrational-rotation return theorem therefore does not extend to $g>1$. A degenerate one-gap law survives in the dependent family (7), but there is no universal three-gap law above multiplier one. The finite computation does not claim that this particular independent example has no eventual pattern.

For comparison, the phase prediction can fail even before the residue obstruction is visible. With $(a,B,g)=(2,10,3/2)$, block $m=2$ has only $n=4,5,6,7$. The prefix values and output floors are

$$
\begin{array}{c|c|c|c|c}
 n&T_0&T_1&T_2&\lfloor3n/2\rfloor\\
 \hline
 4&1&10&100&6\\
 5&1&10&101&7\\
 6&1&11&110&9\\
 7&1&11&111&10
\end{array}
$$

so there is no hit. The limiting phase $\{\log_{10}6\}$ lies in the interval predicted by the $g\le1$ formula, but the discrete samples skip the required unit cells.

An explicit rejected upper endpoint occurs for the same multiplier. Take $h=3$, prefix $w=(1010)_2$, and $m=9$. Then

$$
 L=2^{9-3}=64,
 \qquad
 640\le n<704,
 \qquad
 \Phi_3(w)=1010.
$$

The candidate is $n=674$, but

$$
 \frac32\cdot674=1011=\Phi_3(w)+1.
$$

Here $q\Phi_3(w)=2\cdot1010\equiv1=p-q\pmod3$, exactly the rejected residue in (4).

## Reproducible exact enumeration

The following code enumerates blocks without floating-point logarithms. The upper bound $H$ is deliberately generous, since every hit has $B^h\le pn< p(a^{m+1}-1)$.

~~~~python
def hits(a, B, m, p, q):
    out = []
    upper = p * (a ** (m + 1) - 1)
    H = 0
    while B ** (H + 1) <= upper:
        H += 1

    for h in range(min(m, H) + 1):
        L = a ** (m - h)
        for w in range(a ** h, a ** (h + 1)):
            z = w
            digits = []
            for _ in range(h + 1):
                digits.append(z % a)
                z //= a

            T = 0
            for digit in reversed(digits):
                T = B * T + digit

            n = (q * T + p - 1) // p
            if p * n < q * (T + 1) and w * L <= n < (w + 1) * L:
                out.append((n, h, T))
    return out

for m in range(16):
    if hits(2, 3, m, 5, 3):
        print(m, hits(2, 3, m, 5, 3))
~~~~

The output block exponents are $0,1,7,10,15$, with a second witness in block $7$. The code checks the exact inequalities (1)--(3), so it also checks all prefixes $0\le h\le m$.

## Conclusion

For rational $g>1$, the correct replacement for the $g\le1$ crossing lemma is the one-candidate criterion (2)--(3) together with the residue sieve (4). Skipped unit cells are intrinsic and are indexed explicitly by residues modulo the numerator of $g$. Endpoint behavior is two-sided. Left endpoints can occur infinitely often, upper endpoints are systematically rejected, and dependent radices produce infinitely many phase-endpoint hits. The classical three-return-time mechanism survives only in special degenerate families such as $B=a^\ell$, $g=a^s$, where the successful blocks are eventually an arithmetic progression.
