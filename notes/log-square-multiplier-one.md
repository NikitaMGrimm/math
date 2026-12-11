# Multiplier-one prefixes for \(\lfloor n^{\ln n}\rfloor\)

Set
\[
 V_n=n^{\ln n}=\exp((\ln n)^2),\qquad U_n=\lfloor V_n\rfloor.
\]
The partition-prefix work leaves the full decimal multiplier-one problem open.

## Exact shrinking-target reduction

The decimal word of \(n\) prefixes the decimal word of \(U_n\) exactly when
\[
 n10^k\le U_n<(n+1)10^k
\]
for some \(k\ge0\). Since both endpoints are integers, the floor disappears:
\[
 n10^k\le U_n<(n+1)10^k
 \quad\Longleftrightarrow\quad
 n10^k\le V_n<(n+1)10^k.
\]
Define
\[
 F(x)=\log_{10}\frac{V_x}{x}
 =\frac{(\ln x)^2-\ln x}{\ln 10},
 \qquad
 \lambda(x)=\log_{10}\left(1+\frac1x\right).
\]
The hit condition is
\[
 0\le F(n)-k<\lambda(n).
\tag{1}
\]
The increasing-branch inverse of \(F\) is
\[
 X_k=F^{-1}(k)
 =\exp\left(\frac{1+\sqrt{1+4k\ln 10}}2\right).
\tag{2}
\]
For integer \(n\ge1\), the lower branch contributes only \(n=1\) at
\(k=0\). Indeed, \(F(1)=0\), \(F(2)<0\), and \(F(n)>0\) for \(n\ge3\).
Let \(Y_k\) solve \(F(Y_k)-\lambda(Y_k)=k\). On the increasing branch,
monotonicity gives the exact candidate interval
\[
 X_k\le n<Y_k.
\tag{3}
\]
Its width is
\[
 \tau_k=Y_k-X_k
 =\frac1{\sqrt{1+4k\ln 10}}
 +O\left(\frac1{X_k\sqrt{k}}\right).
\tag{4}
\]
Since \(\tau_k<1\) eventually, there is at most one candidate integer. With
\[
 \rho_k=\lceil X_k\rceil-X_k,
\]
the exact upper-branch test becomes
\[
 \boxed{\text{a full hit at level \(k\) occurs exactly when }\rho_k<\tau_k.}
\tag{5}
\]

## Conditional asymptotic

Let
\[
 D_N=\sup_{0\le t\le1}
 \left|
 \frac1N\#\{1\le k\le N:\rho_k<t\}-t
 \right|
\]
be the star discrepancy of the shrinking-target centers.

**Theorem.** If \(D_N=o(N^{-1/2})\), then the number \(N_1(Y)\) of full decimal hits with \(n\le Y\) satisfies
\[
 N_1(Y)\sim\log_{10}Y.
\tag{6}
\]

On a fixed-ratio block \(K<k\le(1+\delta)K\), (4) makes \(\tau_k\) comparable to \(K^{-1/2}\). The discrepancy hypothesis counts the centers in the variable intervals \([0,\tau_k)\), with an error \(o(\sqrt K)\). A geometric block decomposition then gives
\[
 \#\{k\le K:\rho_k<\tau_k\}
 \sim \sum_{k\le K}\tau_k
 \sim \sqrt{\frac K{\ln10}}.
\]
Since
\[
 F(Y)=\frac{(\ln Y)^2-\ln Y}{\ln10},
\]
the conversion from the \(k\)-cutoff to the \(n\)-cutoff changes the count by \(O(1)\), and (6) follows.

Ordinary equidistribution of \(\rho_k\) only gives \(D_N\to0\). The target length is \(N^{-1/2}\), so a quantitative discrepancy estimate at this scale is the remaining analytic problem.

## Unconditional near-full progress

The signed-crossing method from the growing-prefix work gives, for every fixed \(L>1\), \(\gg_L\ln T\) indices in every sufficiently large interval \([T,LT]\) that share
\[
 \ell_{10}(n)-\log_{10}\ln n-O_L(1)
\]
leading decimal digits with \(U_n\). The loss of \(\log_{10}\ln n+O(1)\) digits is the current gap between the crossing argument and the full condition (5).

## Certified finite search

Directed-rounding interval arithmetic at 220 and 260 decimal digits certified every candidate through \(k=10{,}000\). The hit levels are
\[
\begin{split}
&0,2,3,5,13,16,17,44,76,90,161,221,281,301,406,425,499,554,557,693,\\
&861,893,1002,1136,1534,1910,1919,2109,2154,2373,2629,2767,2791,3420,3426,\\
&3529,3615,3702,3793,3903,4679,5375,5607,5647,5977,5991,6406,7028,7408,\\
&8603,9394,9463,9605,9711.
\end{split}
\]
There are 54 hits with \(n\ge3\), plus \(n=1\). The search reaches
\[
 \lfloor X_{10000}\rfloor
 =
1313795874650370824502031199455830761331856600982261420206595665526.
\]
At \(k=9711\), the certified candidate is
\[
144305205331206196076486786093013272530606807486334239493385490380,
\]
with
\[
F(n)-k\approx6.84\cdot10^{-67}
 \quad\text{and}\quad
\lambda(n)\approx3.01\cdot10^{-66}.
\]
At \(k=9978\), the candidate is a certified miss. Its margin from the endpoint is approximately \(2.41\cdot10^{-67}\).

The natural conjecture remains
\[
 N_1(Y)\sim\log_{10}Y.
\]
The exact equivalence (5), the conditional theorem, the unconditional near-full bound, and the certified finite range isolate the missing input as a critical discrepancy estimate for the explicit sequence \(X_k\).

## Audit of the conditional implication

The implication in (6) is conditional on the quantitative hypothesis
\(D_N=o(N^{-1/2})\). The variable target lengths in the proof can be handled
by a fixed-ratio sandwich. Write \(M=\lfloor(1+\delta)K\rfloor\) and
\(C_N(t)=\#\{1\le k\le N:\rho_k<t\}\). If
\(\tau_-=\min_{K<k\le M}\tau_k\) and
\(\tau_+=\max_{K<k\le M}\tau_k\), then the strict endpoint convention gives

\[
C_M(\tau_-)-C_K(\tau_-)
\le \#\{K<k\le M:\rho_k<\tau_k\}
\le C_M(\tau_+)-C_K(\tau_+).
\]

The discrepancy hypothesis makes each fixed-length difference equal to
\((M-K)t+o(\sqrt K)\). From (4), the endpoint lengths differ by
\(O(\delta K^{-1/2})\), so their main terms differ by
\(O(\delta^2\sqrt K)\), while the block mass is comparable to
\(\delta\sqrt K\). Thus, first letting \(K\to\infty\) at fixed
\(\delta\), and then letting \(\delta\downarrow0\), gives the block
\asymptotic. Summing a geometric block decomposition then gives (6). This
argument supplies no estimate for \(D_N\) itself, so (6) is not an
unconditional asymptotic.

## Certified extension

The reproducible script
[`log_square_multiplier_one_search.py`](log_square_multiplier_one_search.py)
uses Arb ball arithmetic through the pinned `python-flint==0.9.0` package. At
each level it certifies the integer \(n=\lceil X_k\rceil\) by proving
\(n-1<X_k\le n\). It then evaluates

\[
 A=F(n)-k,\qquad
 \lambda=\log_{10}(1+1/n)
\]

as balls. A hit is recorded only after the endpoint inequalities prove
\(0\le A<\lambda\). A miss is recorded only after they prove
\(A\ge\lambda\). Ambiguous intervals trigger a precision doubling, and an
unresolved level aborts the run.

The scan does not omit a second candidate at a small level. For \(X_k\ge e\),
on \([X_k,X_k+1]\) one has
\[
 F'(x)\ge\frac1{(X_k+1)\ln 10}
 >\log_{10}\left(1+\frac1{X_k+1}\right).
\]
Consequently \(Y_k<X_k+1\), so \(\lceil X_k\rceil\) is the only possible
integer for every scanned upper-branch level, including \(k=0\). Here
\(F-\lambda\) is increasing on \([e,\infty)\), which gives the stated
ordering of \(Y_k\).

The command

```text
uv run notes/log_square_multiplier_one_search.py --max-k 1000000
```

certified every upper-branch level \(0\le k\le10^6\). It found 633 levels
with \(n\ge3\), including the 54 levels already listed through \(10{,}000\),
and 579 additional levels above \(10{,}000\). The first additional level is
\(10189\), the last hit in the certified range is \(k=992609\), and the
candidate at the terminal level has 660 decimal digits. Together with the
separate \(n=1\) hit, the reported finite total is 634 hits. The run reached
2351 Arb bits and produced the hit-level SHA-256 digest

```text
4f0dc4bcef2e441427824402f7757682d75e68e3ba7ee1be335c2dde3a27e058
```

This is a finite certificate only. It gives no lower bound beyond the
certified range and does not establish the conjectural asymptotic.

## Finite hit-level and gap statistics

For the certified upper-branch list, write

\[
0=h_0<h_1<\cdots<h_{632}=992609,
\qquad g_i=h_i-h_{i-1}\quad(1\le i\le632).
\]

The cumulative counts obtained from the output line named hit_levels= are

| cutoff \(K\) | \(\#\{i:h_i\le K\}\) |
|---:|---:|
| \(10\) | 4 |
| \(100\) | 10 |
| \(1{,}000\) | 22 |
| \(10{,}000\) | 54 |
| \(100{,}000\) | 209 |
| \(1{,}000{,}000\) | 633 |

The 632 gaps have minimum 1, maximum 15,460, arithmetic mean

\[
\frac{992609}{632}=1570.583860759494\ldots,
\]

and median 815.5. The maximum gap is the interval
\(884902\to900362\). Using nearest-rank quantiles, the 25th, 75th, 90th,
95th, and 99th percentiles are 275, 2050, 4087, 5848, and 9286. Exactly two
gaps equal 1, namely \(2\to3\) and \(16\to17\), so the longest consecutive
run of hit levels has length two.

