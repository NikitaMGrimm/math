# Full suffixes of central binomial coefficients in prime-power bases

Write \(B_n=\binom{2n}{n}\). For a prime \(p\), the full suffix condition for \(B_n^d\) in radix \(p^f\) is \(B_n^d\equiv n\pmod{p^{f\ell}}\), where \(\ell\) is the base-\(p^f\) length of \(n\). The results below concern all \(n\) in the shape \(p^a-p^b\), and separately all binary indices of Hamming weight at most seven for \(d=1\).

## Classification on \(p^a-p^b\)

Let \(a>b\ge0\), \(n=p^a-p^b\), and \(s=a-b\). A necessary condition for any \(d,f\ge1\) is \(b=ds\). Under this condition put
\[
   \Delta=f\lceil(d+1)s/f\rceil-(d+1)s.
\]

- For \(d=1\), the condition is sufficient precisely when \(\Delta=0\) for \(p\ne3\), and when \(\Delta\le1\) for \(p=3\). This holds for all \(s\ge1\). In particular every odd \(f\ge3\) has an extra infinite family in radix \(3^f\), with \(2s\equiv-1\pmod f\), beside the aligned family \(f\mid 2s\).
- For even \(d\), the only possible prime and gap are \(p=2,s=1\). The index is \(n=2^d\), and it qualifies exactly when \(f\lceil(d+1)/f\rceil\le d+2+v_2(d)\).
- For odd \(d\) and \(s\ge f\), the exact rule is
\[
 1+2d J_{p,f}\equiv0\pmod{p^\Delta},\qquad
 J_{p,f}=\sum_{j=0}^{f-1}p^j
         \sum_{\substack{p^j\le u<2p^j\\p\nmid u}}\frac1u. \tag{1}
\]
The bounded set \(s<f\) can be checked by direct modular evaluation. For odd \(d\) in particular the aligned \(s\) give an infinite family \(n=(p^f)^{(d+1)t}-(p^f)^{dt}\) for every \(t\ge1\).

**Proof.** The base-\(p\) length of \(n\) is \(a\). Kummer's theorem or Legendre's floor sum gives \(v_p(B_n)=s\). In the sum the only carries are at \(b<j\le a\), since \(n\bmod p^j=p^j-p^b\ge p^j/2\). The valuation \(v_p(n)=b<a\le f\ell\) must match \(ds\), proving the necessity.

For \(x\ge0\) write \(F(x)=\prod_{j=1}^x j/p^{v_p(j)}\), \(G(x)=\prod_{1\le j\le x,\ p\nmid j}j\), and \(U(x)=F(2x)/F(x)^2\), the unit of \(B_x\). Set \(T=p^a,M=p^b\) and
\[
 D_c=\prod_{j=1}^{cM-1}(1-cT/j)\qquad(c=1,2).
\]
For \(0<j<cM\) one has \(v_p(j)\le b<a\), so the unit of \(cT-j\) is exactly minus the unit of \(j\) times \(1-cT/j\). At \(j=0\) the units of \(cT\) and \(cM\) agree. Reflecting the factors above \(c(T-M)\) gives
\[
 F(cn)=(-1)^{cM-1}\frac{F(cT)}{F(cM)D_c},
 \qquad U(n)=-\frac{U(T)}{U(M)}\frac{D_1^2}{D_2}. \tag{2}
\]
All ratios in the congruences have denominators prime to \(p\) after units are taken.

The identity \(F(px)=F(x)G(px)\) gives
\[
 \frac{U(p^t)}{U(p^{t-1})}
 =\frac{G(2p^t)}{G(p^t)^2}
 =\prod_{\substack{1\le j<p^t\\p\nmid j}}(1+p^t/j)
 \equiv1\pmod{p^{2t}}.
\]
The linear term vanishes since inverses of the units sum to \(0\bmod p^t\) by pairing negatives. This holds for odd \(p\), and for \(p=2,t\ge2\). Here \(b=ds\ge1\), so all ratios between \(U(T)\) and \(U(M)\) obey the estimate. The quotient in (2) is \(1\bmod p^{2b+2}\). Each summand \(cT/j\) in the factors of \(D_c\) has valuation at least \(s\). The first-order expansion of (2) yields
\[
 U(n)\equiv-1-2p^s J_b\pmod{p^{2s}},\qquad
 J_b=\sum_{j=M}^{2M-1}\frac Mj
    =\sum_{j=0}^{b}p^j\sum_{\substack{p^j\le u<2p^j\\p\nmid u}}\frac1u. \tag{3}
\]
The last expression groups by the valuation of the denominator. Its first term is \(1\), and for odd \(p\), \(J_b\equiv1\pmod{p^2}\) by summing the inverses in the \(j=1\) term.

The reduced suffix test is \(U(n)^d\equiv p^s-1\pmod{p^{s+\Delta}}\). For odd \(d\) its difference is congruent to \(-p^s(1+2dJ_b)\pmod{p^{2s}}\). If \(s\ge f\), all terms with \(j\ge f\) disappear at the required precision, giving (1). The same argument at precision \(p^s\) establishes all aligned indices. In the central case \(d=1\), for \(p\ne3\) the coefficient \(1+2J_b\) is a unit. Thus \(v_p(B_n-n)=2s\). For \(p=3,s\ge2\), its valuation is \(1\), and the modulus \(3^{2s}\) for the reduced difference suffices to detect it. This gives \(v_3(B_n-n)=2s+1\). The remaining \(p=3,s=1\) case follows from \(B_6-6=918=27\cdot34\).

For even \(d\), the test modulo \(p^s\) gives \(1\equiv-1\pmod{p^s}\), hence \(p=2,s=1,n=2^d\). The product ratio above implies \(U(2^d)\equiv U(2)=3\pmod8\), so \(v_2(U(2^d)-1)=1\) and \(v_2(U(2^d)+1)=2\). Lifting the even power gives \(v_2(B_{2^d}^{\,d}-2^d)=d+2+v_2(d)\), as claimed.

The \(d=1,\Delta=0\) family was found in the previous phase. The exact valuation, the unaligned \(3^f\) cases and the power rules above are additional consequences of the reflection formula. The arithmetic context is Kummer's carries, prime-power unit formulas, and the classical binomial scaling congruences. [Previous suffix family](reversal-endpoint-prefixes.md), [Granville, *Binomial Coefficients Modulo Prime Powers*](https://www.cecm.sfu.ca/organics/papers/granville/paper/binomial/html/binomial.html), [Barat and Grabner, prime-power equidistribution](https://www.applied.math.tugraz.at/~grabner/Publications/Binomial-spatial.pdf)

## Complete binary table through Hamming weight seven

The table classifies all indices, without a bound on \(n\). The cutoff is the precision at which all possible gaps at least that large have been excluded. A gap is the difference of positions of successive ones.

| Hamming weight | Every gap is below | Full suffix indices |
| --- | --- | --- |
| 1 | vacuous | \(2\) |
| 2 | 4 | \(12,20\) |
| 3 | 3 | \(56\) |
| 4 | 10 | \(240\) |
| 5 | 10 | \(992\) |
| 6 | 20 | \(4032,884928,7604288\) |
| 7 | 24 | \(16256\) |

**Finite certificate.** If \(n\) has \(w\) binary ones, \(v_2(B_n)=w\). Thus at a suffix hit \(n=2^w m\) with \(m\) odd, and the remaining congruence is \(U(n)\equiv m\pmod{2^{\ell_2(m)}}\). The unit formula \(F(2n)=F(n)G(2n)\) gives
\[
 U(n)\equiv G(2n)\prod_{j\ge0}G(\lfloor n/2^j\rfloor)^{-1}\pmod{2^k}.
\]
For \(k\ge3\) the full product of the units modulo \(2^k\) is \(1\). Pair inverses and multiply the four self-inverse units \(1,-1,1+2^{k-1},-1+2^{k-1}\). Thus \(G\) at this precision sees only a \(k\)-digit window. A separation of at least \(k\) between two successive ones prevents any such window meeting both sides. Increasing that separation changes neither collection of nonzero windows, counted with multiplicity, and leaves the low \(k\) digits of \(m\) and \(G(2n)\) fixed. The higher side is already at position at least \(k\), so the count of its windows is unaffected by the boundary at position zero.

At precision \(k\) it is therefore enough to test gaps in \(\{1,\ldots,k\}\), where \(k\) represents every gap at least \(k\). After a successful test at this precision, replace each entry \(k\) by the two options \(k\) or at least \(k+1\) and test at the next precision. Once all gaps are fixed, test the full modulus for that single index. For fixed \(m\) shorter than \(k\), use its actual modulus from the start. Beginning at \(k=3\) this procedure clears every unbounded alternative at the tabled cutoffs. It checks all remaining exact candidates and refuses to report success if any modulus or gap range is still unresolved.

The unit evaluation uses exact shifted products. At precision \(p^k\), take \(W=p^{\lceil k/2\rceil}\), increasing the exponent to \(2\) at \(p=2\) if needed. Writing \(x=uW+r\), each full unit block has the same product modulo \(p^k\) as the first block. This follows from \((uW)^2\equiv0\) and the sum of all unit inverses being \(0\bmod W\). The tail multiplies its unshifted product by \(1+uW\sum_{j\le r,\ p\nmid j}1/j\). These formulas give the exact residues used in the certificate.

**Joint exclusion for the table.** No member also occurs as a full binary prefix. For \(n=2\) use \(B_2=6\) directly. For the other nine indices, the code verifies the integer inequalities
\[
                    4^j<3n^3,\qquad 7\cdot4^{j+1}>22(n+1)^3
\]
for a suitable \(j\). The elementary Wallis bounds and \(3<\pi<22/7\) then give
\[
 (n+1)2^{2n-j-1}<B_n<n2^{2n-j}.
\]
These are consecutive binary prefix cylinders. This certificate applies even to the largest indices without computing the full coefficient.

Verified independently (`suffix_prime_power.py`), comparing 2,975 modular unit evaluations with exact binomial coefficients and checks 736 prime-power family congruences before exhaustively certifying the binary table and its joint exclusions. The local block dependence is an elementary specialization of the classical prime-power digit formulas. The low-weight claim adds a finite exhaustive classification of the full suffix condition. [Barat and Grabner, block-multiplicative unit formulas](https://www.math.tugraz.at/~grabner/Publications/Binomial.pdf)
