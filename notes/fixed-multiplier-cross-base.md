# Fixed multipliers in the cross-base identity problem

Fix \(2\le a<B\), and write a positive integer in base \(a\) as
\[
 n=(e_0e_1\ldots e_m)_a,\qquad a^m\le n<a^{m+1}.
\]
For \(0\le h\le m\), let
\[
 T_h(n)=\sum_{i=0}^h e_iB^{h-i}.
\]
A \(k=0\) multiplier hit means
\[
 \lfloor gn\rfloor=T_h(n).
\]
Put
\[
 c=\frac{a-1}{B-1},\qquad
 \rho=\frac2{1+c},\qquad
 \beta=\log_Ba,\qquad
 \gamma=\log_aB.
\]

## Exact block criterion for \(0<g\le1\)

For fixed \(m,h\), a match in the block \([a^m,a^{m+1})\) exists exactly when
\[
 ga^m-B^h<1
\tag{1}
\]
and
\[
 g(2a^m-1)\ge B^h+c(B^h-1).
\tag{2}
\]
Equivalently,
\[
 ga^m-1<B^h\le
 \frac{g(2a^m-1)+c}{1+c}.
\tag{3}
\]
When these hold, a matching \(n\) occurs in \([a^m,2a^m)\).

To see this, set \(D(n)=gn-T_h(n)\). At the lower endpoint \(T_h(a^m)=B^h\). At \(2a^m-1\),
\[
 T_h(2a^m-1)=B^h+c(B^h-1).
\]
For \(g\le1\), the upward increments of \(D(n)\) are at most one. The two endpoint inequalities force a first crossing inside \([0,1)\). The digit-ratio lower bound
\[
 \frac{T_h(n)}n\ge
 \frac{B^h+c(B^h-1)}{2a^m-1}
\]
gives necessity.

For large \(m\), the limiting phase is
\[
 t_m=m\beta+\log_Bg.
\]
The block-success interval is
\[
 \{t_m\}\in(1-\delta,1),
 \qquad
 \delta=\log_B\rho.
\tag{4}
\]
If \(\beta\) is irrational, every fixed \(0<g\le1\) has block density \(\delta\). For rational \(g\), endpoint exceptions are finite by the \(S\)-unit theorem, so the exact sequence is eventually the phase-rotation sequence and its gaps have at most three values.

## Output-length law

Fix an output length \(h+1\). There is a match in some input block exactly when an integer \(m\ge h\) satisfies
\[
 \frac{(1+c)B^h-c+g}{2g}
 \le a^m<
 \frac{B^h+1}{g}.
\tag{5}
\]
With
\[
 s_h=\gamma h-\log_ag,
 \qquad
 \varepsilon=\log_a\rho,
\]
the limiting output-success phase is
\[
 \{s_h\}\in[0,\varepsilon),
\]
and the missing-length density for irrational \(\gamma\) is
\[
 1-\varepsilon=\log_a\frac a\rho.
\]
The lower endpoint in (5) is included and the upper endpoint is excluded. At the limiting phase boundary \(\{s_h\}=\varepsilon\), equality is accepted exactly when \(g\le c\).

The exact criterion is the union over all \(h\) in (3). A single choice such as \(h=\lceil\log_B(ga^m)\rceil\) does not describe all matches.

## Complete family \(g=a^{-r}\)

Let \(r\ge0\) be an integer and write
\[
 n=a^rt+s,\qquad 0\le s<a^r.
\]
Then \(\lfloor a^{-r}n\rfloor=t\), while the leading base-\(a\) digits of \(n\) are the digits of \(t\). Hence
\[
 \lfloor a^{-r}n\rfloor=T_h(n)
 \quad\Longleftrightarrow\quad
 t=T_h(t).
\]
If \(\widehat{\mathcal S}_1\) includes the one-digit block \(m=0\), then
\[
 \mathcal S_{a^{-r}}=r+\widehat{\mathcal S}_1.
\]
The successful output lengths are exactly those for \(g=1\). Thus irrational radix ratios retain the identity densities and eventual three-gap laws, while rational ratios retain the corresponding periodic patterns.

## The family \(g=B^j\)

For \(j\ge1\), multiplication by \(B^j\) does not simply translate the identity phase. Writing \(h=j+r\),
\[
 T_h(n)=B^jT_r(n)+R,\qquad 0\le R<B^j.
\]
A hit requires the identity condition \(T_r(n)=n\) together with \(j\) additional zero digits after the copied prefix. For example, with \((a,B)=(3,10)\),
\[
 n=21=(210)_3,\qquad 10n=210
\]
is a hit.

## \(g>1\) boundary

The crossing proof for \(0<g\le1\) uses that \(D(n)\) rises by at most one. That property fails for \(g>1\). For \((a,B)=(2,10)\), \(g=3/2\) has a phase-predicted successful block at \(m=2\), but \(n=4,5,6,7\) give no literal match. A separate theory is required above multiplier one.

