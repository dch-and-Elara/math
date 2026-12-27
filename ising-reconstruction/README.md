# Sparse Reconstruction in Ferromagnetic Ising Models: Susceptibility Bounds and Critical Thresholds

Chuhang Ding · Peking University · Paper 15 · 27 December 2026

[PDF](paper/paper.pdf) · [Source](paper/paper.tex) · [Lean statements](../shared/seven-papers/verification/Statements.md#paper-15-01) · [Verification](../shared/seven-papers/README.md) · [BibTeX](../papers-13v2-15-20.bib)

At zero field, divergence of the correlation operator norm characterizes full-sequence sparse reconstruction. For magnetization in a critical square of side $n$, the optimal deterministic sample size has order $n^{1/4}$ for free and plus boundary conditions.

The finite inequality uses zero-field correlations to control random observations with external fields and fixed spins. The tree analysis separates strict subcritical vanishing from reconstruction at the Kesten–Stigum endpoint. The planar and tree statements have distinct hypotheses. The correlation inequalities and the critical estimates used in the applications are explicit inputs where indicated.

## Theorem index

- [`Ising.full_sequence_iff`](../shared/seven-papers/formal/Pins/Equivalence.lean)
- [`Ising.ising_delta_clue`](../shared/seven-papers/formal/Ising/Upper.lean)
- [`Ising.critical_plus_square_clue`](../shared/seven-papers/formal/Ising/PlanarApplications.lean)
- [`Ising.freeBroadcast_arbitrary_exhaustion_vanishing`](../shared/seven-papers/formal/Ising/InfiniteTree.lean)
- [`Ising.freeBroadcast_endpoint_exhaustion`](../shared/seven-papers/formal/Ising/TreeExhaustion.lean)
- [`Ising.freeBroadcast_leaf_majority_reconstruction`](../shared/seven-papers/formal/Ising/TreeMajority.lean)

## Reproduction

Run `tectonic paper.tex` in the [paper](paper/) directory to typeset the manuscript. The shared Lean 4.37.1 build assigns 50 modules, 6,551 physical lines and 840 Lean theorem declarations to this paper. See the [build and audit instructions](../shared/seven-papers/README.md#reproduction) and [AI contribution disclosure](../AI_DISCLOSURE.md).
