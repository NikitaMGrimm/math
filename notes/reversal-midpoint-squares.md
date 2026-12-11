# Reversal-square prefixes at the midpoint

Let \(R_b(n)\) reverse the natural base-\(b\) word for \(n\). A hit of length \(L\) has nonzero terminal digit, \(R_b(n)\ne n\), and the first \(L\) digits of \(n^2\) give \(R_b(n)\). [Paper 1 §7.1](../preprints/self-prefix-seven-bases/self-prefix-seven-bases.tex#L2195)

## Midpoint classification for \(b\equiv2\pmod4\)

Suppose \(b=4m+2\ge6\), set \(N=b^L\) and \(S=b^2/2+m\), and take the radius \(N^{2/3}/b\) about \(N/2\). For all sufficiently large \(L\), the hits in this radius are exactly
\[
 n=N/2-1-\left(b^2/2+3m+1\right)-A b^t,\qquad L=2t+h,
\]
where \(h=2\) or \(3\) and \(A\) is a natural \(h\)-digit base-\(b\) palindrome satisfying
\[
                       S b^h\le A^2<(S+1)b^h. \tag{1}
\]
In base ten the window \(|n-10^L/2|\le 10^{2L/3}/10\) contains no reversal-square hits for sufficiently large \(L\). Its two intervals are \(5200\le A^2<5300\) and \(52000\le A^2<53000\). The first contains no square and the second allows only \(A=229,230\), neither a palindrome.

**Proof.** The square has \(2L\) digits. If \(q=|n-N/2|\), the leading \(L\) digits are \(N/4+(n-N/2)+H\), where \(H=\lfloor q^2/N\rfloor\). Exclude \(q=0\), since \(n\) would end in zero. Let \(j\) be the smallest integer with \(b^j>2q+b\), so \(j\ge2\), and put \(k=L-j\). Uniformly in the window \(k\to\infty\) and
\[
 b^k\ge N/(b(2q+b)),\qquad H/b^k\le2/b^2+o_b(1).
\]
A nonnegative shift of at most \(2q\) from a terminating mantissa at one of the first two places preserves its first \(k\) digits.

For \(n>N/2\), the leading digits of \(n\) and of its putative reversal come from the terminating words for \(1/2\) and \(1/4\). These start with \(b/2\) and with \(m,b/2\), respectively, and continue with zeros. Reversal gives \(n\equiv b^2/2+m\) and \(R_b(n)\equiv b/2\pmod{b^k}\). Thus \(H\equiv b/2-b^2/2-m\pmod{b^k}\). Its least nonnegative representative is \(b^k\) minus a fixed positive constant, contradicting the bound on \(H/b^k\).

For \(n<N/2\), complement all \(L\) digits. Complementation commutes with padded reversal, so
\[
 n^*=N/2+q-1,\qquad R_L(n^*)=3N/4+q-1-H.
\]
The two shifts are nonnegative since \(H\le q-1\). The leading digits of \(3/4\) are \(3m+1,b/2\) and zeros. Reversal now gives \(H\equiv (b^2/2+3m+1)-b/2=S\pmod{b^k}\). Hence \(H=S\) and \(q\asymp_b\sqrt N\).

Take \(t_0=\lfloor L/2\rfloor-2\) and \(h_0=L-2t_0\). The leading and trailing \(t_0\) digits are fixed by the same argument since \(2q+1<b^{L-t_0}\). Write
\[
 n^*=N/2+E b^{t_0}+b^2/2+3m+1,\quad
 R_L(n^*)=3N/4+R_{h_0}(E)b^{t_0}+b/2.
\]
Since \(H=S\), the two coefficients of \(b^{t_0}\) agree. Thus \(E\) is a width-\(h_0\) padded palindrome, and \(h_0=4\) or \(5\) leaves finitely many possibilities. For each fixed block, \(q^2/N\) tends to \(E^2/b^{h_0}\) with a strictly positive error, which gives a weak lower and strict upper endpoint for the limiting interval. Strip equally many zero digits from either end to obtain a natural palindrome \(A\) of width \(h\). The quotient becomes \(A^2/b^h\), between \(b^{h-2}\) and \(b^h\). Since \(b<S<S+1<b^2\), only \(h=2,3\) are possible. Conversely construct \(n\) from any such palindrome and increase \(t\). The displayed reversal and interval test give a hit. The last digit of \(n\) is nonzero since the last digit \(3m+1\) of \(n^*\) is below \(b-1\). Also \(R_b(n)/N\to1/4\) and \(n/N\to1/2\).

## Infinitely many radices from a Pell equation

For width two, put \(A=d(b+1)\) with the repeated digit \(d\). The lower endpoint for \(d^2\) in (1) is below \((2b^2-3b+2)/4\) by \((b+2)/(4(b+1)^2)\). Its upper endpoint is above that integer by less than \(1\). Thus (1) is equivalent to
\[
       d^2=(2b^2-3b+2)/4
       \quad\Longleftrightarrow\quad
       x^2-2y^2=-7,\qquad x=4b-3,\quad y=4d.
\]
Start with \((x,y)=(5,4)\) and repeatedly multiply \(x+y\sqrt2\) by \(17+12\sqrt2\). The norm and congruences \(x\equiv5\pmod{16}\), \(y\equiv0\pmod4\) are preserved. Both coordinates increase and \(x>y>0\), hence \(0<d<b\). Every step after the seed gives a new \(b\equiv2\pmod4\), starting with \(46,1538\). Each has a hit for every sufficiently large even length. Width three also gives \(b=30\) with \(A=(3,27,3)_{30}=3513\).

## Exhaustive search

Split \(n=a u+c\) where \(u=b^{\lfloor L/2\rfloor}\) and \(v=b^{\lceil L/2\rceil}\). For either suffix power \(S_0=b^{L-1}\) or \(b^L\), the condition becomes
\[
 \left\lfloor n^2/S_0\right\rfloor
      =v R_{\lfloor L/2\rfloor}(c)+R_{\lceil L/2\rceil}(a).
\]
For fixed \(a\), bound the increasing function \(n^2/(vS_0)\) on its block of roots, respecting the crossover \(n^2=b^{2L-1}\). Each possible integer floor determines \(c\) uniquely, and the candidate interval has uniformly bounded size for fixed \(b\). The work is \(O_b(b^{\lceil L/2\rceil})\) integer trials plus digit extraction.

The original midpoint search recovers the 12 nonpalindromic terms of OEIS A059795 through length 14. Lengths \(2,4,6,7,8,10,12\) have counts \(1,2,1,1,2,4,1\), respectively, ending at \(610679929273\). An independent exact block search extends the exhaustive range through length 17. It finds the new length-15 term \(756028308875175\), no length-16 term, and the two length-17 entries \(22020444169998484\) and \(99179549703856389\). Four later b-file entries are also checked directly. Global decimal infinitude remains open. See [the length-17 certificate](reversal-square-length-17.md). [OEIS A059795](https://oeis.org/A059795/b059795.txt)
The extension adds the length-count triple (1, 0, 2) at lengths 15, 16, and 17.

The focused literature check examined the classical linear reverse-multiple problem and the original binary families. The midpoint result uses the quadratic term of a power prefix and termination of the two outer digit blocks. [Sloane, *2178 And All That*](https://arxiv.org/abs/1307.0453), [Kendrick, *Young Graphs: 1089 et al.*](https://cs.uwaterloo.ca/journals/JIS/VOL18/Kendrick/ken1.pdf)

Verified independently with exact integer arithmetic through length 14, the exact block search through length 17, brute-force comparisons, and direct tests of the midpoint and Pell families.
