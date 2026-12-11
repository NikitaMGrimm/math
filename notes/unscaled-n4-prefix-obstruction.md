# A sparse obstruction for unscaled binary-to-decimal \(n^4\) prefixes

Let \(A(n)\) be the integer obtained by reading the binary word of \(n\) as a decimal word. The full unscaled binary-to-decimal prefix problem for \(n^4\) asks whether
\[
 A(n)10^k\le n^4<(A(n)+1)10^k
\]
for some \(k\ge0\). The cross-base preprint leaves infinitude of such \(n\) open.

## Theorem

No positive power of two is a full unscaled hit. More precisely, for every \(m\ge1\), the binary word of \(2^m\) does not prefix the decimal word of \(2^{4m}\).

## Proof

The binary word of \(n=2^m\) is \(10^m\), so \(A(n)=10^m\). If it were a prefix of \(n^4=2^{4m}\), then for some \(k\ge0\)
\[
 10^{m+k}\le 2^{4m}<(10^m+1)10^k.
\]
After division by \(10^m\), this becomes
\[
 10^k\le\left(\frac85\right)^m
 <10^k\left(1+10^{-m}\right).
\tag{1}
\]
The lower inequality and \((8/5)^4<10\) imply \(k<m/4\). Multiplying the strict upper inequality in (1) by \(5^m\) gives
\[
 0\le 8^m-5^m10^k
 <5^m10^{k-m}
 =\frac{5^k}{2^{m-k}}.
\]
Since \(k<m/4\),
\[
 \frac{5^k}{2^{m-k}}
 <\frac{5^{m/4}}{2^{3m/4}}
 =\left(\frac5{8^3}\right)^{m/4}<1.
\]
The middle expression is an integer, so it must equal zero. That would give
\[
 8^m=5^m10^k,
\]
which is impossible for \(m\ge1\) because the right side is divisible by \(5\) and the left side is not. \(\square\)

## Certified block search

The binary reinterpretation can be updated exactly by
\[
 R(1)=1,\qquad
 R(n+1)=R(n)+10^t-\frac{10^t-1}{9},
 \qquad t=v_2(n+1).
\]
Using arbitrary-precision integer interval bounds for each binary prefix block, the exact prefix test found only \(n=1\) in
\[
 1\le n\le10^8,
\]
in every block \(2^m\le n<2^{m+1}\) for \(m\le1000\), and in the isolated block \(2^{5000}\le n<2^{5001}\). The block certificate covers every integer below
\[
2^{1001}\approx2.14\cdot10^{301}
\]
without enumerating the individual integers.

For \(2^m\le n<2^{m+1}\), writing \(x=n/2^m\) and \(F_m=R(n)/10^m\), the exact condition is
\[
 0\le \frac{(8/5)^m}{10^k}x^4-F_m<10^{-m}.
\]
This exposes the coupled shrinking-target structure. The phase drift is \(\log_{10}(8/5)\), while \(F_m\) depends on the entire binary word.

## Fixed sparse binary words

The power-of-two obstruction extends to every fixed binary word followed by a long zero tail. Fix \(E\ge1\), put \(A=R(E)\), and let \(n=E2^t\). Then \(R(n)=A10^t\). A full hit would imply
\[
 0\le E^48^t-A5^t10^k<\frac{10^k}{2^t}.
\]
The lower inequality gives
\[
 \frac{10^k}{2^t}\le\frac{E^4}{A}\left(\frac45\right)^t.
\]
For sufficiently large \(t\), the right side is below \(1\), forcing
\[
 E^48^t=A5^t10^k.
\]
The \(5\)-adic valuations of the two sides are incompatible once \(t>4v_5(E)\). Thus every fixed binary prefix followed by an arbitrarily long zero tail gives only finitely many \(n^4\) hits.

## A broader sparse-family question

The general cross-base Subspace-Theorem argument already shows that an infinite \(n^4\) hit sequence with a bounded number of binary digit runs is impossible. Consequently, any infinite sequence of hits must have binary run count tending to infinity. The remaining problem requires binary words whose nonzero positions vary with \(m\), with no fixed finite-run template.

More precisely, for every fixed run count \(r\), only finitely many hits have at most \(r\) binary runs. The same holds for every fixed Hamming weight \(w\). Writing
\[
 n=\sum_{i=1}^{w}2^{e_i},\qquad
 R(n)=\sum_{i=1}^{w}10^{e_i},
\]
the prefix inequalities produce a bounded-length \(S\)-unit relation for \(S=\{2,5\}\). The Subspace Theorem and the finiteness of nondegenerate \(S\)-unit equations give the result, uniformly over moving support positions \(e_i\).

The same method handles every two-parameter family
\[
 U\,0^s\,1^\ell\,V
\]
with fixed binary words \(U,V\) and variable \(s,\ell\). If \(u=[U]_2\), \(v=[V]_2\), \(A=[U]_{10}\), and \(C=[V]_{10}\), then with \(h=s+|V|\) and \(M=h+\ell\),
\[
 n=(u+1)2^M-2^h+v,
\qquad
 9R(n)=(9A+1)10^M-10^h+9C.
\]
These formulas again yield a bounded-length \(S\)-unit relation. Fixed \(\ell\) admits an additional elementary modular obstruction, so only finitely many values of \(s\) can hit.

Exact arbitrary-precision searches found no hits for fixed weights \(2\le w\le5\) over the following ranges:

| Weight | Largest binary exponent tested | Words tested | Hits |
|---:|---:|---:|---:|
| 2 | 2000 | 2,001,000 | none |
| 3 | 160 | 682,640 | none |
| 4 | 60 | 521,855 | none |
| 5 | 58 | 5,006,386 | none |

Any infinite unscaled binary-to-decimal \(n^4\) hit sequence must therefore leave every fixed run-count and fixed-weight family. The finiteness results are qualitative and ineffective.

