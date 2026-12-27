# Affine Rigidity of Monotone Functions and Sharp Spectral-Band Compression

Chuhang Ding · Peking University · Paper 17 · 27 December 2026

[PDF](paper/paper.pdf) · [Source](paper/paper.tex) · [Lean statements](../shared/seven-papers/verification/Statements.md#paper-17-04) · [Verification](../shared/seven-papers/README.md) · [BibTeX](../papers-13v2-15-20.bib)

Simultaneous matching of minors compares linear and coordinate observations of monotone functions. The paper classifies equality in several finite alphabets and proves sharp bounds on affine degree for functions with restricted Fourier support.

First-level rigidity over prime alphabets extends to general finite fields with a translation-aperiodicity condition on the orders. The ring statements distinguish the trivial ring and the nonzero case, and separate Boolean lexicographic first moments from arbitrary orders. Under the separation hypothesis in the Boolean subspace theorem, the sharp uniform degree is $\min(k,n)+r$, where $r$ is the subspace dimension.

## Theorem index

- [`Affine.monotone_affine_rigidity`](../shared/seven-papers/formal/Affine/Rigidity.lean)
- [`Affine.binary_moment_threshold`](../shared/seven-papers/formal/Affine/Moments.lean)
- [`Affine.FiniteAlphabet.theorem4`](../shared/seven-papers/formal/Affine/FullTheorem.lean)
- [`Affine.FiniteAlphabet.prime_monotone_affine_common_order`](../shared/seven-papers/formal/Affine/FullCanonical.lean)
- [`Affine.FiniteAlphabet.boolean_lex_firstMoment`](../shared/seven-papers/formal/Affine/LexTheorem.lean)
- [`Affine.FiniteAlphabet.High.D97`](../shared/seven-papers/formal/Affine/BandResults.lean)
- [`Affine.Band.D98`](../shared/seven-papers/formal/Affine/BandResults.lean)
- [`Affine.Band.D99`](../shared/seven-papers/formal/Affine/BandResults.lean)
- [`Affine.Band.D100_all`](../shared/seven-papers/formal/Affine/BandResults.lean)
- [`Affine.Band.D101`](../shared/seven-papers/formal/Affine/BandResults.lean)

## Reproduction

Run `tectonic paper.tex` in the [paper](paper/) directory to typeset the manuscript. The shared Lean 4.37.1 build assigns 82 modules, 10,860 physical lines and 1,103 Lean theorem declarations to this paper. See the [build and audit instructions](../shared/seven-papers/README.md#reproduction) and [AI contribution disclosure](../AI_DISCLOSURE.md).
