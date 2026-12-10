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

The same calculation explains why this family does not provide an obvious source of hits. The full-prefix window has relative width \(10^{-m}\), while the nearest distinct integer comparison after clearing denominators is already separated at a larger exponential scale.

## A broader sparse-family question

For a fixed binary word \(w\) repeated with a long zero tail, its decimal reinterpretation has the form \(C10^m+D\), while the corresponding integer is \(E2^m+F\). A similar argument may exclude many such families by comparing the first nonzero integer gap after clearing denominators. The remaining \(n^4\) problem requires binary words whose nonzero positions vary with \(m\).

