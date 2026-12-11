# An extended exact scan above multiplier one

The rational criterion in [the positive-multiplier memo](g-positive-cross-base-memo.md) was applied exhaustively to the independent example

\[
(a,B,g)=\left(2,3,\frac53\right).
\]

For each input block \(2^m\le n<2^{m+1}\), every prefix length \(0\le h\le m\) and every binary prefix word were tested with integer inequalities. If \(w\) is the binary prefix and \(T\) is the same word read in base three, the only possible candidate is

\[
n=\left\lceil\frac{3T}{5}\right\rceil,
\qquad
3T\le5n<3(T+1),
\]

together with the input-cylinder condition

\[
w2^{m-h}\le n<(w+1)2^{m-h}.
\]

The complete successful block list through \(m=32\) is

```text
0, 1, 7, 10, 15, 18, 26, 29
```

The successive gaps are

```text
1, 6, 3, 5, 3, 8, 3
```

Thus the finite computation exhibits five distinct gap sizes, including the new gap 8. The witnesses at the new blocks are

\[
\begin{array}{c|c|c|c|c}
m&n&h&[n]_2&T_h(n)=[n]_3\\
\hline
18&366688&12&1011001100001&611146\\
18&438720&12&1101011000111&731200\\
18&460653&12&1110000011101&767755\\
26&81456767&17&100110110101110111&135761278\\
26&103682187&17&110001011100001000&172803645
\\
29&1041777937&19&11111000011000010001&1736296561\\
29&1037305912&19&11110111010100000010&1728843186
\end{array}
\]

For every row, \(\lfloor5n/3\rfloor=T_h(n)\). The scan checks all prefix words in each block, so the displayed absence of other successful blocks through 32 is exhaustive. It gives a stronger finite disproof of any universal three-gap law above multiplier one. It says nothing about eventual gaps for this particular example.
