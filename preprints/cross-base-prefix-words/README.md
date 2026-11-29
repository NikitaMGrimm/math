# [Cross-base prefix words: exact return times, multiplier spectra and digit rigidity](cross-base-prefix-words.pdf)

**Pages:** 10 · **Date:** 2026-11-29 · **Files:** [PDF](cross-base-prefix-words.pdf) · [TeX](cross-base-prefix-words.tex) · **Lean 4 (Sec. 1):** [lean/](../../lean/) · **Web page:** https://nikitamgrimm.github.io/math/preprints/cross-base-prefix-words/

## Abstract

The decimal word for $110$ begins its binary word $1101110$. We characterize the lengths admitting such an integer in every pair of radices. In binary and decimal the missing decimal lengths have density $\log_2(10/9)$ and gaps $3,16,19$. The first gap of $16$, from $628$ to $644$, answers the question in OEIS A342363. Successful binary lengths have density $\log_{10}(9/5)$ and gaps $3,4,7$. For a base-$a$ input word copied into radix $B>a$, we locate the full-word transition for power outputs at $d=\log_a B$. We prove a Hausdorff gauge law for powers and for radix-exponential counts with irrational logarithmic drift. Ordinary and primitive decimal necklaces admit long consecutive runs of partial matches at every multiplier. In independent radices, at an algebraic multiplier, a positive copied fraction forces the input run count to tend to infinity for rational power outputs. The same holds for radix-exponential outputs with a rational negative power of the index, an algebraic leading constant and a power-saving relative error. For two dependent radix pairs we give the complete unscaled necklace lists.

## Verification & Open Questions

- **Audit & formalization:** Independent adversarial LLM full-manuscript audit passed on the delivered TeX/PDF pair (byte-identical four-pass `pdflatex` rebuilds across distinct time zones and source-date epochs, 10 pages, zero warnings/bad boxes). Section 1 (Proposition 1.2 & Theorem 1.1: OEIS A341282 / A342363) is formally verified in zero-dependency Lean 4.20 ([lean/](../../lean/), 63 public theorems, standard axioms only); Sections 2–5 are unformalized. Not yet human peer-reviewed.
- **Attribution notes:** Credits OEIS A181929 (Latimer), A341282/A342363 (Schott, Diophante, Marcus), Cao–Yu, Beresnevich–Velani, Mosquera–Shmerkin, and Schlickewei's Subspace Theorem. Companion note: [arithmetic-function-prefix-words.md](../../notes/arithmetic-function-prefix-words.md).
- **Open:** Infinitude of full unscaled binary-to-decimal hits in $n^4$, decimal necklaces, and balanced decimal words; exact physical Fourier dimension of actual necklace counts.

## SHA-256

```text
fd0e94a13ad9f41e7584ea95c6439f0fc09d3355867fb8c3b2f5b7ea9d4e042e  cross-base-prefix-words.tex
42885c9fb43d3942f6cb4aad5c5cc5f64c959b2cd5f5f6134d7d9c4261b9b684  cross-base-prefix-words.pdf
```

## Citation

```bibtex
@misc{Grimm2026CrossBasePrefixWords,
  title        = {Cross-base prefix words: exact return times, multiplier spectra and digit rigidity},
  author       = {Nikita Maximilian Grimm},
  year         = {2026},
  month        = nov,
  howpublished = {Preprint, \url{https://nikitamgrimm.github.io/math/preprints/cross-base-prefix-words/}}
}
```
