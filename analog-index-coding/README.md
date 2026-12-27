# Source regularity and decoder constraints in analog network coding

Chuhang Ding · Peking University · Paper 18 · 27 December 2026

[PDF](paper/paper.pdf) · [Source](paper/paper.tex) · [Lean statements](../shared/seven-papers/verification/Statements.md#paper-18-05) · [Verification](../shared/seven-papers/README.md) · [BibTeX](../papers-13v2-15-20.bib)

The position of a uniform Lipschitz constraint changes the attainable rates of a real-valued network. The two parts compare bounded gains throughout, bounded decoder gains with a Borel sender, and definable downstream maps.

Part I gives the support and sliding-entropy laws. Its robust row-space conclusion is for single-broadcast index coding. Part II treats decoder-only regularity, exact success and fixed formats. In Part II, §2.5, zero upper information dimension permits every nonnegative rate for a point mass. Otherwise every positive-rate source group must reach all sinks requesting it. A fair binary source and an isolated sink give a squared-error floor of $1/4$. In §5.3, integration over affine traces uses completed-product measurability, with separate Borel and discrete cases. External analytic and geometric results enter through the explicit hypotheses of the corresponding Lean statements.

The two parts have independent section and reference numbers. See [Part I](paper/part1.tex), [Part II](paper/part2.tex) and the [full closed-interval endpoint](../shared/seven-papers/formal/Network/ZeroInfoBoundary.lean).

## Theorem index

- [`Network.assouad_subcritical_region`](../shared/seven-papers/formal/Network/Subcritical.lean)
- [`Network.dimension_one_region`](../shared/seven-papers/formal/Patches/Dimension.lean)
- [`Network.sliding_robust_region`](../shared/seven-papers/formal/Network/SlidingLower.lean)
- [`Network.Align.robust_rows`](../shared/seven-papers/formal/Network/AlignAssembly.lean)
- [`Network.Source.equal_dimension_separation`](../shared/seven-papers/formal/Network/SourceSeparation.lean)
- [`Network.format_RMS_rate`](../shared/seven-papers/formal/Network/FormatTheoremOne.lean)
- [`Network.format_pure_compact_interval_RMS_region`](../shared/seven-papers/formal/Network/FormatPureRMSAffine.lean)
- [`Network.format_pure_zero_corrected_scaling`](../shared/seven-papers/formal/Network/ZeroInfoBoundary.lean)
- [`Network.ZeroInfoExample.uncorrected_formula_fails`](../shared/seven-papers/formal/Network/ZeroInfoExample.lean)
- [`Network.affine_traces_atom_bound`](../shared/seven-papers/formal/Network/TraceAtom.lean)
- [`Network.application_fano_same_law_affine_separation`](../shared/seven-papers/formal/Network/ApplicationFano.lean)
- [`Network.program_curve_grid_polynomial`](../shared/seven-papers/formal/Network/CurveGridUniform.lean)

## Reproduction

Run `tectonic paper.tex` in the [paper](paper/) directory to typeset the manuscript. The shared Lean 4.37.1 build assigns 320 modules, 40,445 physical lines and 3,298 Lean theorem declarations to this paper. See the [build and audit instructions](../shared/seven-papers/README.md#reproduction) and [AI contribution disclosure](../AI_DISCLOSURE.md).
