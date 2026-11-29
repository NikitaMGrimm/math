# [Growing prefix words in combinatorial triangles and factorial sequences](triangles-and-factorial-prefixes.pdf)

**Pages:** 16 · **Date:** 2026-11-29 · **Files:** [PDF](triangles-and-factorial-prefixes.pdf) · [TeX](triangles-and-factorial-prefixes.tex) · **Web page:** https://nikitamgrimm.github.io/math/preprints/triangles-and-factorial-prefixes/

## Abstract

In bases two and four, every positive multiplier gives infinitely many Pascal rows whose full index prefixes a scaled central or neighboring entry. A full column index occurs on every sufficiently large bit scale. In the decimal Gaussian triangle at $q=10$, the only successful four-digit row indices are 1111, 1122 and 1123, with two, two and 1,118 columns respectively. For $q=b^u$ with positive integral $u$, we classify the successful columns and count $(\log_b X)^2/(2u)+O(\log X)$ successful rows through $X$. For ordinary Pascal rows we determine the square-root threshold for coverage at the largest candidate suffix and the change in the multiplier moments at order two. For six factorial-scale sequences, including factorials and Bell numbers, the entire word $\lfloor n^\alpha\rfloor$ prefixes the scaled output at $X^{1-\alpha}/((1-\alpha)\ln b)$ indices through $X$, up to a power-saving error, for $0<\alpha<10/29$. For hyperfactorials and superfactorials the range is $0<\alpha<89/588$. For the first six sequences we characterize compatible fixed shifts and, for $0<\alpha<1/3$, give their counting function, including cutoffs inside a contributing interval.

## Verification & Open Questions

- **Audit:** Independent adversarial LLM full-manuscript audit passed on the delivered TeX/PDF pair (byte-identical four-pass `pdflatex` rebuilds across distinct time zones and source-date epochs, 16 pages, zero warnings/bad boxes). Not yet human peer-reviewed or formalized in Lean 4.
- **Attribution notes:** Builds on [Paper 1](../self-prefix-seven-bases/README.md), [Paper 9](../partitions-quasipolynomial-factorial-prefixes/README.md), and [Paper 11](../growing-prefix-functions/README.md); credits Diaconis, Cai–Hildebrand–Li, Sargos/Rivat–Sargos, Robert, and OEIS A006099/A076219. Companion note: [continued-fraction-prefix-words.md](../../notes/continued-fraction-prefix-words.md).
- **Open:** Every-multiplier central decimal Pascal full-row-index hits; optimal exponent ranges for factorial-scale full-word counts; full-index denominator asymptotic for Euler's $e$.

## SHA-256

```text
c911d5dedd5bcdad94fdffc961dba4f9df8bc860b35c3aa3fcbe5d5c343069cb  triangles-and-factorial-prefixes.tex
1384a6fc5b68cc05426754e5be9a1f4930fc7a04fc316abd2280982a51b41f1a  triangles-and-factorial-prefixes.pdf
```

## Citation

```bibtex
@misc{Grimm2026TriangleFactorialPrefixes,
  title        = {Growing prefix words in combinatorial triangles and factorial sequences},
  author       = {Nikita Maximilian Grimm},
  year         = {2026},
  month        = nov,
  howpublished = {Preprint, \url{https://nikitamgrimm.github.io/math/preprints/triangles-and-factorial-prefixes/}}
}
```
