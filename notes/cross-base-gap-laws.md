# Cross-base gap laws for full digit prefixes

Fix integers \(2\le a<B\). A positive integer \(n\) has its base-\(B\) word at the beginning of its base-\(a\) word when the digits of \([n]_B\), read as a base-\(a\) prefix, agree with the first digits of \([n]_a\). This is the identity-output direction of the block criterion in [*Cross-base prefix words*](../preprints/cross-base-prefix-words/cross-base-prefix-words.tex).

Let \(\mathcal S_{a,B}\) be the set of block exponents \(m\ge1\) for which some \(n\in[a^m,a^{m+1})\) has this property. Let \(\mathcal M_{a,B}\) be the set of \(B\)-word lengths \(H+1\), \(H\ge1\), for which no \(n\in[B^H,B^{H+1})\) has this property.

## The two phase intervals

Set
\[
 \gamma=\log_a B,\qquad
 \beta=\log_B a=\gamma^{-1},\qquad
 c=\frac{a-1}{B-1},
\]
and
\[
 \rho=\frac{2}{1+c}=\frac{2(B-1)}{B+a-2},\qquad
 \delta=\log_B\rho,\qquad
 \varepsilon=\log_a\rho.
\]
The inequalities \(1<\rho<B\) and \(1<\rho<a\) give \(0<\delta,\varepsilon<1\).

For \(m\ge1\), put \(H(m)=\lceil\beta m\rceil\). The exact block criterion is
\[
 m\in\mathcal S_{a,B}
 \quad\Longleftrightarrow\quad
 \frac{a^m}{B^{H(m)}}>\frac{1+c}{2}
 \quad\Longleftrightarrow\quad
 \{m\beta\}>1-\delta,
\tag{1}
\]
when \(\gamma\) is irrational. The last equivalence uses
\[
 \frac{a^m}{B^{\lceil\beta m\rceil}}
 =B^{\{m\beta\}-1}.
\]

For a fixed output length \(H+1\), the only possible source block is \(m=\lfloor\gamma H\rfloor\). The same criterion gives
\[
 H+1\in\mathcal M_{a,B}
 \quad\Longleftrightarrow\quad
 \{\gamma H\}\ge\varepsilon.
\tag{2}
\]
Thus successful blocks visit the interval \((1-\delta,1)\) under rotation by \(\beta\), while missing output lengths visit \([\varepsilon,1)\) under rotation by \(\gamma\).

For completeness, the integer form behind (1) is
\[
 \Delta_{m,H}
 =2a^m(B-1)-(B+a-2)B^H.
\]
The block criterion requires \(\Delta_{m,H}\ge B-a\). Since
\[
 \Delta_{m,H}\equiv B-a\pmod{B-1},
\]
this is equivalent to \(\Delta_{m,H}>0\), which gives the strict inequality in (1). The same congruence prevents an endpoint equality in (1) or (2).

## General gap theorem

**Theorem.** Assume \(\log_a B\notin\mathbb Q\).

1. The successful block exponents \(\mathcal S_{a,B}\) have natural density \(\delta\), and their successive gaps take at most three values.
2. The missing output lengths \(\mathcal M_{a,B}\) have natural density \(1-\varepsilon\), and their successive gaps take at most three values.
3. Every gap value that occurs in either sequence occurs infinitely often. Neither gap sequence is eventually periodic.

For either phase interval \(I\) and rotation angle \(\theta\), define
\[
 \mathbb T=\mathbb R/\mathbb Z,\qquad
 A_r(I,\theta)=
 I\cap R_\theta^{-r}I
 \cap\bigcap_{1\le t<r}R_\theta^{-t}(\mathbb T\setminus I),
 \qquad
 R_\theta(x)=x+\theta\pmod1.
\]
The limiting frequency of gap \(r\) is
\[
 \frac{|A_r(I,\theta)|}{|I|}.
\tag{3}
\]
Consequently,
\[
 \sum_r\frac{|A_r(I,\theta)|}{|I|}=1,
 \qquad
 \sum_r r\frac{|A_r(I,\theta)|}{|I|}=\frac1{|I|}.
\tag{4}
\]

**Proof.** Equations (1) and (2) turn the two sequences into visits of irrational rotations to proper interval representatives. The successful interval is \((1-\delta,1)\), while the missing-length interval is \([\varepsilon,1)\). The endpoint congruence excludes orbit hits at either relevant boundary, so either half-open convention gives the same return sequence. Weyl equidistribution gives the two densities. The first-return map of an irrational rotation to an interval has at most three return times. This is the classical three-return-time lemma, obtained by cutting the interval at the two closest-return orbit points from the continued-fraction induction. It is often called Slater's return-time theorem. The return atoms have constant return times, and minimality makes every nonempty atom recur infinitely often. This proves the gap assertions and the frequency formula (3). Kac's return-time identity gives (4).

If one of the gap sequences had an eventual period with total period \(P\), then a phase \(x\) at a sufficiently late visit would satisfy
\[
 R_\theta^{kP}(x)\in I\qquad(k=0,1,2,\ldots).
\]
The number \(P\theta\) is irrational, so these phases are dense in the circle. This would force \(I\) to be the whole circle, contradicting \(0<|I|<1\). \(\square\)

When \(\gamma=p/q\in\mathbb Q\) in lowest terms, \(B^q=a^p\). The exact block quotient \(a^m/B^{\lceil\beta m\rceil}\) is \(p\)-periodic in \(m\), and the fixed-output quotient \(a^{\lfloor\gamma H\rfloor}/B^H\) is \(q\)-periodic in \(H\). Hence \(\mathcal S_{a,B}\) and \(\mathcal M_{a,B}\) are periodic subsets of their respective indices. The fractional-part reformulation in (1) is restricted to the irrational case because \(m\beta\in\mathbb Z\) can occur.

The residue tests are explicit. Write \(m=pt+r\), \(0\le r<p\). Then
\[
 \frac{a^m}{B^{\lceil\beta m\rceil}}
 =\frac{a^r}{B^{\lceil qr/p\rceil}},
\]
so \(m\in\mathcal S_{a,B}\) exactly when
\[
 \frac{a^r}{B^{\lceil qr/p\rceil}}>\frac{1+c}{2}.
\tag{5}
\]
Likewise write \(H=qt+s\), \(0\le s<q\), and put \(r_s=\lfloor ps/q\rfloor\). The output length \(H+1\) is missing exactly when
\[
 \frac{a^{r_s}}{B^s}\le\frac{1+c}{2}.
\tag{6}
\]
Thus the block pattern has period \(p\), the missing-length pattern has period \(q\), and their densities are the proportions of residues passing (5) and (6).

For example, \(a=4\), \(B=8\) gives \(\gamma=3/2\), \(c=3/7\), and \((1+c)/2=5/7\). The successful blocks are exactly \(m\equiv0\pmod3\), while the missing output lengths are exactly those with \(H\equiv1\pmod2\).

The return-time input is N. B. Slater, “Gaps and steps for the sequence \(n\theta\) mod 1,” *Proceedings of the Cambridge Philosophical Society* 63 (1967), 1115–1123.

## Binary-to-\(B\) checks

Take \(a=2\). If \(B=2^q p\) with \(p>1\) odd, then
\[
 \gamma=\log_2 B,\qquad
 \varepsilon=\log_2\frac{2(B-1)}B,\qquad
 1-\varepsilon=\log_2\frac{B}{B-1}.
\]
For \(H\ge1\), writing \(m_H=\lfloor\log_2(B^H)\rfloor\), the missing-length test becomes
\[
 H+1\in\mathcal M_{2,B}
 \quad\Longleftrightarrow\quad
 2^{m_H+1}(B-1)\le B^{H+1}.
\tag{7}
\]
This is an integer-only test. If \(B\ge4\) is a power of two, every length has a match and the missing set is empty.

    def missing(B, H):
        P = B**H
        m = P.bit_length() - 1
        return (1 << (m + 1)) * (B - 1) <= B**(H + 1)

    def first_missing_and_gaps(B, Hmax=10_000):
        lengths = [H + 1 for H in range(1, Hmax) if missing(B, H)]
        gaps = {b - a for a, b in zip(lengths, lengths[1:])}
        return lengths, gaps

For the listed bases, the first six missing lengths and the gap values seen before \(H=10{,}000\) are

| \(B\) | First missing lengths | Gaps seen |
|---:|:---|:---|
| 3 | \(2,4,6,7,9,11\) | \(1,2\) |
| 5 | \(4,7,10,13,16,19\) | \(3,4\) |
| 6 | \(4,6,11,16,18,23\) | \(2,3,5\) |
| 7 | \(2,7,12,17,22,27\) | \(1,5,6\) |
| 10 | \(4,7,10,13,32,35\) | \(3,16,19\) |
| 12 | \(6,18,30,35,42,47\) | \(5,7,12\) |
| 14 | \(17,22,27,43,48,53\) | \(5,16,21\) |

For \(B=10\), (7) recovers the missing lengths in A341282 and the three gaps in A342363. The new general statement explains the same finite-gap phenomenon for every multiplicatively independent pair of radices.

## Follow-up questions

1. Express the three actual return times directly through continued-fraction data for \(\log_a B\) and the two endpoint lengths \(\delta,\varepsilon\).
2. Give a closed frequency formula for the three gaps in the general pair \((a,B)\).
3. Extend the return-time description to copied words with a fixed multiplier or a prescribed partial length.
