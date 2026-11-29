# [Prime and perfect-power prefix posets](prime-and-power-prefix-posets.pdf)

**Pages:** 12 · **Date:** 2026-11-29 · **Files:** [PDF](prime-and-power-prefix-posets.pdf) · [TeX](prime-and-power-prefix-posets.tex) · **Web page:** https://nikitamgrimm.github.io/math/preprints/prime-and-power-prefix-posets/

## Abstract

In every integer radix $b\ge2$, the number of comparable prime pairs up to $X$ is $X\log\log X/((\log b)\log X)+O_b(X/\log X)$. The number of prime ancestors of a prime has normal order $\log\log X/\log b$. Yet a locally full-dimensional set of digit sequences has prime-prefix count through length $L$ growing faster than $\log L$. For $d$th powers of integral degree $d\ge2$ with roots at most $N$, an extension is primitive if its appended block has positive value. On every nonempty periodic set of roots the primitive height is asymptotic to $\log\log N/\log d$ and the primitive width deficit is $N^{1/d+o(1)}$. The pair count has a continuous nonconstant periodic leading coefficient. With all roots allowed, we determine the eventual ordinary width, including the Pell correction for squares in nonsquare radices. Finally, counting reduced fractions whose numerator starts the denominator gives a periodic second term with explicit one-sided logarithmic cusps.

## Verification & Open Questions

- **Audit:** Independent adversarial LLM full-manuscript audit passed on the delivered TeX/PDF pair (byte-identical four-pass `pdflatex` rebuilds across distinct time zones and source-date epochs, 12 pages, zero warnings/bad boxes). Not yet human peer-reviewed or formalized in Lean 4.
- **Attribution notes:** Credits Harman, Guth–Maynard, Ford, Maynard, Ridout, Schlickewei, Matveev, Miller et al. (Polymath REU §4.1), and OEIS A024770/A164840/A000010. Companion note: [joint-prefix-suffix-fourier-spectra.md](../../notes/joint-prefix-suffix-fourier-spectra.md).
- **Open:** Sharp growth rate of longest prime prefix chains between super-$\log\log X$ and $O(\log X)$; sharp logarithmic order of prime width deficit; secondary term for unaligned primitive power height.

## SHA-256

```text
f5d39d40beaf7884f5daf23acb9177fb782d83a9798efa2fe0c8a3dfb14f11fa  prime-and-power-prefix-posets.tex
41ddb6e29e3988bf3725b6f10f32c110a8586894e3d81e87b14fdf969883ca41  prime-and-power-prefix-posets.pdf
```

## Citation

```bibtex
@misc{Grimm2026PrimePowerPrefixPosets,
  title        = {Prime and perfect-power prefix posets},
  author       = {Nikita Maximilian Grimm},
  year         = {2026},
  month        = nov,
  howpublished = {Preprint, \url{https://nikitamgrimm.github.io/math/preprints/prime-and-power-prefix-posets/}}
}
```
