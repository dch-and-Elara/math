# Theorem index · Paper 21

[Classification and stability for consecutive Hadamard powers](paper/paper.pdf)

The tables group the proof by mathematical topic. Each name links to the Lean source. The [signature table](verification/statements.tsv) gives the exact types, including hypotheses and type classes. [Audit.lean](formal/Audit.lean) checks selected statements in a separate file.

The arrays are labelled and dephased in the classification. Gauge changes are handled separately. The description allows the seed set to be empty. It does not settle seed existence for every order.

## Two polygons and the product invariant

- [`PhasePowers.two_polygon`](formal/Article/Rounding.lean#L55)
- [`PhasePowers.Pair.allocate`](formal/Article/Allocation.lean#L29)

## Gram identities, classification and dephasing

- [`PhasePowers.Classification_gram`](formal/Article/Classification.lean#L50), [`PhasePowers.classification`](formal/Article/Classification.lean#L28)
- [`PhasePowers.ungauged`](formal/Article/Gauge.lean#L27)

## Parity of admissible rectangles and odd orders

- [`PhasePowers.even_rectangle`](formal/Article/Parity.lean#L65)
- [`PhasePowers.odd_classification`](formal/Article/Classification.lean#L43)

## Intersections of circles

- [`PhasePowers.one_common`](formal/Article/Orbits.lean#L60), [`PhasePowers.intersect_seed`](formal/Article/Orbits.lean#L86), [`PhasePowers.Orbit.same`](formal/Article/Orbits.lean#L50)

## Seed counts and labelled circles

- [`PhasePowers.each_circle`](formal/Article/Count.lean#L24), [`PhasePowers.circle_count`](formal/Article/Count.lean#L46), [`PhasePowers.seed_limit`](formal/Article/Count.lean#L62)
- [`PhasePowers.rectangle_limit`](formal/Article/Gauge.lean#L43)

## Circle embeddings and Hausdorff dimension

- [`PhasePowers.embedded`](formal/Article/Circles.lean#L25), [`PhasePowers.finite_union`](formal/Article/Circles.lean#L73)
- [`PhasePowers.dimension`](formal/Article/Dimension.lean#L54)

## Order four and the incidence graph

- [`PhasePowers.Four.six`](formal/Article/Four.lean#L99)
- [`PhasePowers.Four.records`](formal/Article/Nine.lean#L19), [`PhasePowers.Four.nine`](formal/Article/Nine.lean#L35)
- [`PhasePowers.Four.k33`](formal/Article/Bipartite.lean#L77)

## Newton estimates, separation and integer recovery

- [`PhasePowers.Moment.flat`](formal/Article/Budget.lean#L34)
- [`PhasePowers.polygon`](formal/Article/Residual.lean#L79)
- [`PhasePowers.Pair.allocate`](formal/Article/Allocation.lean#L29), [`PhasePowers.Pair.restricted`](formal/Article/Allocation.lean#L45)
- [`PhasePowers.integer_round`](formal/Article/Rounding.lean#L10)

## Common supports and block errors

- [`PhasePowers.Ready.same_support`](formal/Article/Support.lean#L69)
- [`PhasePowers.Ready.rectangle`](formal/Article/Rectangle.lean#L51)
- [`PhasePowers.Ready.cross_raw`](formal/Article/Crossing.lean#L43)

## Odd-index rounding and uniqueness

- [`PhasePowers.Ready.odd_small`](formal/Article/Recover.lean#L50)
- [`PhasePowers.odd_recovery`](formal/Article/Rounding.lean#L49)
- [`PhasePowers.regular_ready`](formal/Article/Constants.lean#L57)

## Corner graph and its invariance

- [`PhasePowers.Seed.degree`](formal/Article/Corners.lean#L73), [`PhasePowers.Seed.partners`](formal/Article/Corners.lean#L67)
- [`PhasePowers.widths`](formal/Article/Widths.lean#L31)
- [`PhasePowers.count_iso`](formal/Article/Invariance.lean#L10), [`PhasePowers.automorphism`](formal/Article/Invariance.lean#L45), [`PhasePowers.gauge_count`](formal/Article/Invariance.lean#L27)

## Derivative kernel and component count

- [`PhasePowers.derivative`](formal/Article/Derivative.lean#L59)
- [`PhasePowers.formula`](formal/Article/Kernels.lean#L73), [`PhasePowers.row_kernel`](formal/Article/Kernels.lean#L68), [`PhasePowers.row_bound`](formal/Article/Kernels.lean#L32)

## Recovery for both parities and the empty locus

- [`PhasePowers.Ready.recover`](formal/Article/Metric.lean#L83)
- [`PhasePowers.accurate`](formal/Article/Rounding.lean#L39)
- [`PhasePowers.original_global`](formal/Article/Stability.lean#L54), [`PhasePowers.empty_original`](formal/Article/Stability.lean#L69)

## Derivative at a nonseed

- [`PhasePowers.off_seed`](formal/Article/Kernels.lean#L90)

## Optimal exponent and finite test

- [`PhasePowers.sharp`](formal/Article/Exponent.lean#L57), [`PhasePowers.no_faster`](formal/Article/Exponent.lean#L19)
- [`PhasePowers.global_linear`](formal/Article/Global.lean#L58)
- [`PhasePowers.lower`](formal/Article/Lower.lean#L24)
- [`PhasePowers.detect`](formal/Article/Criterion.lean#L59), [`PhasePowers.algorithm`](formal/Article/Criterion.lean#L71)

## Order-four crossing and exponent

- [`PhasePowers.Four.comps`](formal/Article/Walsh.lean#L58), [`PhasePowers.Four.kernel_three`](formal/Article/Walsh.lean#L66), [`PhasePowers.Four.sharp_four`](formal/Article/Walsh.lean#L71)

## Harmonic estimates and disk allocation

- [`PhasePowers.Moment.cumulative`](formal/Article/Budget.lean#L43)
- [`PhasePowers.double_disk`](formal/Article/Clustering.lean#L44)

## Multiplicity two

- [`PhasePowers.harmonic_estimate`](formal/Article/Stability.lean#L24), [`PhasePowers.harmonic_global`](formal/Article/Stability.lean#L32), [`PhasePowers.empty_harmonic`](formal/Article/Stability.lean#L47)

## Multiplicity one

- [`PhasePowers.index_one`](formal/Article/Single.lean#L14), [`PhasePowers.single_global`](formal/Article/Single.lean#L41), [`PhasePowers.single_empty`](formal/Article/Single.lean#L53), [`PhasePowers.single_exact`](formal/Article/Single.lean#L61)

## Real points and the eighteen nonreal components in order four

- [`PhasePowers.Four.real_eq`](formal/Article/Arcs.lean#L25), [`PhasePowers.Four.branch_embedding`](formal/Article/Arcs.lean#L80), [`PhasePowers.Four.ends`](formal/Article/Arcs.lean#L87), [`PhasePowers.Four.two_arcs`](formal/Article/Arcs.lean#L150), [`PhasePowers.Four.arc_count`](formal/Article/Arcs.lean#L180), [`PhasePowers.Four.unique_circle`](formal/Article/Arcs.lean#L207), [`PhasePowers.Four.local_piece`](formal/Article/Arcs.lean#L215), [`PhasePowers.Four.all_arcs`](formal/Article/Arcs.lean#L242)

## Two-sided Gram residual and odd-index bounds

- [`PhasePowers.gram_residual`](formal/Article/Statements.lean#L10), [`PhasePowers.odd_seed_bounds`](formal/Article/Statements.lean#L22)

## Small-product branch and nearest roots

- [`PhasePowers.Ready.simple_nearest`](formal/Article/Statements.lean#L30)

## Row error, unique rounding and ratio allocation

- [`PhasePowers.single_nearest`](formal/Article/Statements.lean#L37), [`PhasePowers.single_disk`](formal/Article/Statements.lean#L48)
