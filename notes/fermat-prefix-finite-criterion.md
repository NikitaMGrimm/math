# An explicit algebraic cutoff for Fermat prefix cells

Let

\[
 F_n=2^{2^n}+1,
 \qquad
 N_g(X)=\#\{1\le n\le X:n\preceq_2 gF_n\},
\]

where \(n\preceq_2 y\) means that \(n\) is the complete binary word at the
beginning of \(y\). Equivalently, there is an integer \(s\ge0\) with

\[
 n2^s\le y<(n+1)2^s.
\tag{1}
\]

The Fermat count in Section 6 of [*Consecutive full index words on doubly
exponential orbits*](../preprints/doubly-exponential-orbit-prefixes/doubly-exponential-orbit-prefixes.tex)
has an \(O_g(1)\) error for algebraic \(g\). This note gives an explicit
cutoff and an exact finite-block criterion. The computation below uses only
integer and rational arithmetic.

The cell bookkeeping follows the finite-cylinder convention in the companion
[binary–Zeckendorf prefix note](binary-zeckendorf-prefix-words.md). Here the
Fermat term \(+1\) becomes the two carry thresholds in (3).

## The finite-block criterion

Write \(g=2^j c\) uniquely with \(j\in\mathbb Z\) and \(1\le c<2\). For
an integer \(L\ge0\), put

\[
 a_L=c2^L,
 \qquad t_L=\lfloor a_L\rfloor+1,
 \qquad \delta_L=t_L-a_L,
 \qquad \varepsilon_r=2^{-2^r}.
\]

Consider the index block

\[
 I_L=\{n\in\mathbb Z:2^L\le n<2^{L+1}\}.
\]

Suppose \(L\ge1\) and

\[
 (2-c)2^L>1,
 \qquad
 a_L\varepsilon_{2^L}<1,
 \qquad
 2^{2^L}+j\ge L.
\tag{2}
\]

Then the hits in \(I_L\) are given exactly by

\[
 \begin{cases}
 \{t_L-1\},&\delta_L/a_L>\varepsilon_{t_L-1},\\
 \{t_L\},&\delta_L/a_L\le\varepsilon_{t_L},\\
 \varnothing,&\varepsilon_{t_L}<\delta_L/a_L\le\varepsilon_{t_L-1}.
 \end{cases}
\tag{3}
\]

The first condition in (2) places \(t_L-1\) and \(t_L\) in the index block.
The second controls the possible carry from the \(+1\) in \(F_n\). The last
condition makes the suffix exponent used below nonnegative.

Indeed, for \(n\in I_L\), set \(s=2^n+j-L\). Under (2), \(s\ge0\) and

\[
 2^{-s}gF_n=a_L(1+\varepsilon_n).
\tag{4}
\]

The value in (4) lies in \([2^L,2^{L+1})\). Dividing it by an additional
factor of two gives a value below \(n\), while multiplying it by two gives a
value above \(n+1\), for every \(n\in I_L\). Thus this is the only possible
suffix cell.

The second condition in (2) implies that the integer part of (4) is either
\(t_L-1\) or \(t_L\). For \(n=t_L-1\), the upper inequality in (1) is
equivalent to

\[
 \varepsilon_{t_L-1}<\delta_L/a_L.
\]

For \(n=t_L\), the lower inequality is equivalent to

\[
 \delta_L/a_L\le\varepsilon_{t_L}.
\]

The remaining endpoint inequality follows from \(a_L\varepsilon_n<1\).
This proves (3), including both equality conventions.

The empty case in (3) is the interval

\[
 \mathcal M_{L,t}
 =\left[
 \frac{t2^{-L}}{1+\varepsilon_{t-1}},
 \frac{t2^{-L}}{1+\varepsilon_t}
 \right),
 \qquad t=t_L.
\tag{5}
\]

Thus (5) is an exact multiplier cell whenever (2) holds. It is the finite
version of the missing-block interval used in the log-star argument.

## An explicit algebraic cutoff

Let \(c\) be algebraic and let

\[
 P(x)=\sum_{k=0}^D a_kx^k\in\mathbb Z[x]
\]

be its primitive minimal polynomial. Set

\[
 M_P=\max\left(1,\sum_{k=1}^D k|a_k|3^{k-1}\right),
 \qquad
 K_P=\left\lceil\log_2 M_P\right\rceil.
\tag{6}
\]

Define \(L_0=L_0(g,P)\) to be the maximum of the least integers \(L\ge1\)
satisfying the following three conditions, respectively,

\[
 (2-c)2^L>1,
\tag{7}
\]

\[
 2^{2^L}+j\ge L,
\tag{8}
\]

\[
 2^{2^L}>D2^L+K_P+2.
\tag{9}
\]

The three inequalities persist after they first hold. For (8), use the
growth of \(2^{2^L}-L\). For (9), square the left side when \(L\) increases.
For \(L\ge1\), the omitted middle condition in (2) is automatic because
\(a_L<2^{L+1}\) and \(2^{2^L}>L+1\).

### Theorem

For every \(L\ge L_0\), the Fermat prefix hits in \(I_L\) consist of exactly
one index,

\[
 \{n\in I_L:n\preceq_2 gF_n\}
 =\{\lfloor c2^L\rfloor\}.
\tag{10}
\]

Put

\[
 H_0(g)=\#\{1\le n<2^{L_0}:n\preceq_2 gF_n\}.
\]

Consequently, for every real \(X\ge2^{L_0}\),

\[
 \left|N_g(X)-\log_2X\right|
 \le |H_0(g)-L_0|+1
 \le 2^{L_0}.
\tag{11}
\]

#### Proof

It remains to show that the first case of (3) always holds for \(L\ge L_0\).
Put \(r=t_L2^{-L}\). Since \(\delta_L>0\), one has \(r>c\). If the first
case failed, then

\[
 \frac{r-c}{c}=\frac{\delta_L}{a_L}
 \le\varepsilon_{t_L-1},
\]

and hence

\[
 0<r-c<2\,2^{-2^{t_L-1}}
 \le 2^{1-2^{2^L}}.
\tag{12}
\]

The rational number \(r\) cannot be a root of the irreducible polynomial
\(P\). If \(D>1\), this follows because \(r\) is rational. If \(D=1\), the
only root is \(c\), while \(r>c\). Therefore the integer

\[
 2^{DL}P(r)=\sum_{k=0}^D a_kt_L^k2^{(D-k)L}
\]

is nonzero, and

\[
 |P(r)|\ge2^{-DL}.
\tag{13}
\]

The derivative of \(P\) has absolute value at most \(M_P\) on \([1,2]\), so
the mean value theorem gives

\[
 r-c\ge\frac{2^{-DL}}{M_P}.
\tag{14}
\]

Condition (9) makes the right side of (12) strictly smaller than the right
side of (14), a contradiction. The first case of (3) follows, proving (10).

For (11), let \(L=\lfloor\log_2X\rfloor\). The complete blocks below
\(I_{L_0}\) contribute \(H_0(g)\), the complete blocks from \(I_{L_0}\)
through \(I_{L-1}\) contribute \(L-L_0\), and the current block contributes
some \(e\in\{0,1\}\). Writing

\[
 N_g(X)=H_0(g)+L-L_0+e
\]

and \(\log_2X=L+\theta\) with \(0\le\theta<1\) gives (11). \(\square\)

The bound is effective from the displayed polynomial coefficients together
with the finite count \(H_0(g)\). It also shows that the algebraic part of
the Fermat theorem has an eventual exact pattern, rather than only a bounded
discrepancy.

## Two consequences

For a dyadic normalized multiplier \(c=p/2^q\) with
\(2^q\le p<2^{q+1}\), the number \(a_L\) is an integer for \(L\ge q\). In
particular, for

\[
 g=2^j\frac p{2^q},
\]

every block \(I_L\) with \(L\ge q+1\) and \(2^{2^L}+j\ge L\) has the exact
single hit

\[
 n=p2^{L-q}.
\tag{15}
\]

This gives a directly checkable family of multiplier counts. The extra \(1\) in
the lower bound \(L\ge q+1\) keeps the successor candidate inside the next
block at the largest possible value of \(p\).

For \(g=\sqrt2\), take \(P(x)=x^2-2\). Then \(D=2\), \(M_P=6\), and
\(K_P=3\). The three cutoffs in (7)--(9) give \(L_0=2\). Hence

\[
 \{n\in I_L:n\preceq_2\sqrt2F_n\}
 =\{\lfloor2^L\sqrt2\rfloor\}
 \quad(L\ge2).
\]

The only hit below \(4\) is \(n=1\), so \(H_0(\sqrt2)=1\) and (11) gives

\[
 |N_{\sqrt2}(X)-\log_2X|\le2
 \quad(X\ge4).
\tag{16}
\]

The exact hits through \(n=12\) are \(1,5,11\).

## Audit of the log-star estimate

The missing-block recurrence in the preprint is valid after the finite-block
hypotheses are imposed. If blocks \(L<L'\) are both missing and
\(a_L=t_L-\Delta\), then \(2^{L'-L}\Delta\ge1\). Otherwise the next ceiling
index is \(2^{L'-L}t_L\), and its upper missing threshold is smaller than the
earlier lower threshold. Since

\[
 \Delta\le a_L2^{-2^{t_L-1}},
 \qquad
 t_L-1\ge2^L,
 \qquad
 \log_2a_L<L+1,
\]

successive late missing lengths satisfy

\[
 L'\ge2^{2^L}-1.
\tag{17}
\]

Iterating the binary logarithm in (17) gives the claimed
\(O_g(1+\log_2^*X)\) upper bound.

The current proof needs two finite-prefix qualifications. It must first ensure
that the two candidate indices lie in \(I_L\) and that the suffix exponent is
nonnegative. The algebraic separation also has to cover the equality case at
the left endpoint of (5). The choice \(t_L=\lfloor c2^L\rfloor+1\) gives
\(t_L2^{-L}>c\), including when \(c2^L\) is an integer, so the integer lower
bound (13) applies. With these qualifications, the log-star statement and the
dense \(G_\delta\) construction have the stated boundary behavior.

The explicit algebraic cutoff does not control a general transcendental
multiplier. Nested missing cells remain available there, and the
\(\log_2^*X\) scale in the general upper bound is therefore the correct scope
of this argument.

## Reproducible computation

Run the standard-library script from the repository root.

~~~text
python3 notes/fermat-prefix-finite-criterion.py
~~~

It evaluates \(F_n\) exactly through \(n=12\), checks (3) for a finite family
of rational multipliers on every safe block in that range, and checks (15) for
the tested dyadic family. It also recomputes the integer cutoff in (9) for
\(x^2-2\). The run is free of floating-point operations.

The script prints

~~~text
exact safe-block checks: 61
dyadic single-hit checks: 50
sqrt(2) algebraic cutoff: D=2 M=6 K=3 L_alg=2
sqrt(2) early hits below 4: [1]
sqrt(2) hits through 12: [1, 5, 11]
all exact checks passed
~~~

The finite computation does not prove (10). The proof above supplies the
infinite tail and the computation checks the endpoint conventions and the
rational family against the original integer prefix inequalities.

An independent audit extended the finite checks to 465 normalized rational
multipliers, 10,740 safe blocks, 57,120 exact index comparisons, 33 missing-cell
endpoint tests, and quadratic checks for \(\sqrt2\), \(\sqrt3\), \(\varphi\),
and \((1+\sqrt3)/2\). It found no endpoint or cutoff defect.
