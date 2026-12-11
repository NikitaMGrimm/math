# Nominal one-hit excursions for binary \(F_5\)

The Fourier phase-transition preprint leaves an interval open for the bounded-count cutoff of the binary Franel sequence \(F_5\). Its nominal success arc is
\[
 I_5=(4/15,3/5).
\]
Using cells of width \(1/15\), the success cells and retained cells are
\[
 \mathcal S=\{4,5,6,7,8\},\qquad
 \mathcal R=\{0,1,2,3,9,10,11,12,13,14\}.
\]
The nominal carry graph has edges
\[
 i\longmapsto 2i+\varepsilon\pmod {15},\qquad \varepsilon\in\{0,1\},
\]
when both endpoints lie in \(\mathcal R\).

## Exact graph calculation

The retained successors are

| Cell | Retained successors |
|---:|:---|
| 0 | 0, 1 |
| 1 | 2, 3 |
| 2 | — |
| 3 | — |
| 9 | 3 |
| 10 | — |
| 11 | — |
| 12 | 9, 10 |
| 13 | 11, 12 |
| 14 | 13, 14 |

The only recurrent retained components are the loops at \(0\) and \(14\). After removing those loops, the paths from a recurrent state to a recurrent state with exactly one success state are

| Start | Carry word | State path | End |
|---:|:---:|:---|---:|
| 0 | \(\texttt{1110}\) | \(0,1,3,7,14\) | 14 |
| 0 | \(\texttt{1111}\) | \(0,1,3,7,0\) | 0 |
| 14 | \(\texttt{0000}\) | \(14,13,11,7,14\) | 14 |
| 14 | \(\texttt{0001}\) | \(14,13,11,7,0\) | 0 |
| 14 | \(\texttt{010010}\) | \(14,13,12,9,3,7,14\) | 14 |
| 14 | \(\texttt{010011}\) | \(14,13,12,9,3,7,0\) | 0 |

The longer \(010010\) and \(010011\) excursions are valid one-hit transitions. A reduction that retains only the shortest \(0000\) and \(1110\) paths loses these branches.

The proof is finite. A route from \(0\) reaching a recurrent state after one success must use \(0\to1\to3\to7\), because the route through \(2\) enters a success cell that cannot reach a recurrent state without another success. A route from \(14\) uses either
\[
14\to13\to11\to7
\]
or
\[
14\to13\to12\to9\to3\to7.
\]
The two outgoing edges from \(7\) lead to \(14\) and \(0\), which gives the table.

For any fixed \(H\), delete the recurrent loops and restrict to paths with at most \(H\) visits to \(\mathcal S\). The remaining graph is acyclic. There are \(O(H)\) excursions, and distributing their positions over a path of length \(O(u)\) gives \(O_H(u^H)\) transition patterns per branch.

## Endpoint scale

The \(F_5\) expansion used by the preprint is
\[
F_5(n)=\frac{4}{\pi^2\sqrt5}\,2^{5n}n^{-2}
\left(1-\frac{4}{5n}+\frac{7}{25n^2}+O(n^{-3})\right).
\]
The nominal cutoff interval is
\[
\left[\frac{15}{11},\frac{18}{13}\right].
\]
The lower value \(15/11\) corresponds to the one-pulse pattern with \(d=3,j=1\), while \(18/13\) is the generic translated-cubic upper scale. The graph calculation supplies the finite nominal transition language needed for a bounded-count upper argument. The moving \(O(2^{-m})\) endpoint layer still requires the shadowing estimate from the preprint before the nominal graph can be promoted to the literal prefix system.

The result is a finite combinatorial reduction of the open interval. It does not close the Fourier sieve at every transition denominator.

