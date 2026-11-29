# [Growing words in oscillating recurrences: harmonic resonances, prime indices and digit-sum peaks](oscillating-recurrence-prefixes.pdf)

**Pages:** 12 · **Date:** 2026-11-29 · **Files:** [PDF](oscillating-recurrence-prefixes.pdf) · [TeX](oscillating-recurrence-prefixes.tex) · **Web page:** https://nikitamgrimm.github.io/math/preprints/oscillating-recurrence-prefixes/

## Abstract

Let $u_n=\Re((3+4i)^n)$. In base five, $|u_n|$ and $|u_{2n}|$ never both begin with $1$, yet both start with $\lfloor r\log_5 n\rfloor$ consecutive fours infinitely often for every $0<r<2$. We classify the common multipliers allowing arbitrarily deep simultaneous prefixes at a cosine and its second harmonic when each prescribed word is either a one followed by zeros or a run of maximal digits. The admissible multipliers form a closed countable subset of the positive reals consisting of rational and quadratic numbers. We determine the initial-phase, frequency and joint Hausdorff dimensions, including the change of exponent when a signed harmonic is negated in a negative radix. For each fixed positive multiplier and phase, every algebraic modulus $R>1$ gives an almost-sure full-prime-word count asymptotic to $\ln\ln X/\ln b$ in the angular frequency. Finally, for digit-sum words in radix-aligned outputs, a Gaussian limit against the cosine density gives peaks of order $b^L/L^{3/4}$ and their exact profile.

## Verification & Open Questions

- **Audit:** Independent adversarial LLM full-manuscript audit passed on the delivered TeX/PDF pair (byte-identical four-pass `pdflatex` rebuilds across distinct time zones and source-date epochs, 12 pages, zero warnings/bad boxes). Not yet human peer-reviewed or formalized in Lean 4.
- **Attribution notes:** Credits OEIS A066771 (Margolius), Berger–Eshun, Kim–Rams–Wang, Beresnevich–Velani, Baker–Wüstholz, and Brun–Titchmarsh. Companion note: [digit-sum-power-prime-prefixes.md](../../notes/digit-sum-power-prime-prefixes.md).
- **Open:** Full-prime-word asymptotic at the specific angle of $3+4i$; deterministic plateau endpoint $r=2/3$; individual-frequency digit-sum peak profile.

## SHA-256

```text
723cc6a646e32d20470e6ca313954511579f70a46e64a1fd2779f479e7299ed4  oscillating-recurrence-prefixes.tex
4eb7a17b453f54643f2be56e224c0a3a2867e01d6c87da11e0264bea6e89294b  oscillating-recurrence-prefixes.pdf
```

## Citation

```bibtex
@misc{Grimm2026OscillatingRecurrencePrefixes,
  title        = {Growing words in oscillating recurrences: harmonic resonances, prime indices and digit-sum peaks},
  author       = {Nikita Maximilian Grimm},
  year         = {2026},
  month        = nov,
  howpublished = {Preprint, \url{https://nikitamgrimm.github.io/math/preprints/oscillating-recurrence-prefixes/}}
}
```
