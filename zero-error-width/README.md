# Width obstructions in zero-error coding: Guard graphs, finite matrix products, and the Lovász bound

Chuhang Ding · Peking University · Paper 16 · 27 December 2026

[PDF](paper/paper.pdf) · [Source](paper/paper.tex) · [Lean statements](../shared/seven-papers/verification/Statements.md#paper-16-02) · [Verification](../shared/seven-papers/README.md) · [BibTeX](../papers-13v2-15-20.bib)

Guard graphs turn the fixed-width growth problem for zero-error codes into a joint spectral radius. If the Lovász number has a conjugate of strictly larger modulus, a positive density of bounded-width cuts forces a uniform exponential gap below the Lovász bound.

The gap applies in particular to odd cycles of length at least seven. The statement is conditional on the arithmetic hypothesis for general graphs. It does not require that an unrestricted sequence attain the Lovász bound. The graph inputs include an optimal representation, with the classical value for odd cycles. The fixed-width matrix description, stationary attainment theorem and semialgebraic finiteness criterion are separate results.

## Theorem index

- [`Width.GuardGrowth.bounded_width_jsr`](../shared/seven-papers/formal/GuardGrowth/Main.lean)
- [`Width.GuardGrowth.Det.approximation`](../shared/seven-papers/formal/GuardGrowth/DetRates.lean)
- [`Width.semialgebraic_finite_attainment_jsr`](../shared/seven-papers/formal/Width/JSR.lean)
- [`Persistence.stationary_attainment`](../shared/seven-papers/formal/Persistence/Attain.lean)
- [`Width.graph_conclusions`](../shared/seven-papers/formal/Rate/Corollary.lean)
- [`Width.odd_cycle_conclusions`](../shared/seven-papers/formal/Rate/Corollary.lean)
- [`Width.nondet_width_density_gap`](../shared/seven-papers/formal/Width/Nondeterministic.lean)
- [`Width.rectangle_rank_cut_density_zero`](../shared/seven-papers/formal/Width/RankDensity.lean)
- [`Width.unfolding_rank_density_gap`](../shared/seven-papers/formal/Width/RankGap.lean)

## Reproduction

Run `tectonic paper.tex` in the [paper](paper/) directory to typeset the manuscript. The shared Lean 4.37.1 build assigns 108 modules, 11,895 physical lines and 1,216 Lean theorem declarations to this paper. See the [build and audit instructions](../shared/seven-papers/README.md#reproduction) and [AI contribution disclosure](../AI_DISCLOSURE.md).
