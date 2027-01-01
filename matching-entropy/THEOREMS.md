# Theorem index · Paper 23

[A six-vertex extremal principle for perfect-matching entropy](paper/paper.pdf)

The tables group the proof by mathematical topic. Each name links to the Lean source. The [signature table](verification/statements.tsv) gives the exact types, including hypotheses and type classes. [Audit.lean](formal/Audit.lean) checks selected statements in a separate file.

Edge marginals must come from a probability distribution on perfect matchings. The universal bound allows parallel edges with distinct labels. The compact extremal problem uses the simple complete graph on six vertices. The project includes the required OddWheel modules.

## Maximum entropy and continuity

- [`MatchingEntropy.attains`](formal/Article/Family.lean#L62)
- [`MatchingEntropy.continuous`](formal/Article/Continuity.lean#L56)
- [`MatchingEntropy.restricted`](formal/Article/Realize.lean#L47)

## Odd cuts and the matching polytope

- [`MatchingEntropy.Net.edmonds`](formal/Article/Edmonds.lean#L71), [`MatchingEntropy.Net.poly_iff`](formal/Article/Edmonds.lean#L89)

## Tight-cut additivity

- [`MatchingEntropy.Net.Split.exact_D`](formal/Article/Tight.lean#L76)
- [`MatchingEntropy.Net.Split.W_add`](formal/Article/Glue.lean#L78)
- [`MatchingEntropy.Net.children`](formal/Article/Split.lean#L61)

## Merging parallel edges

- [`MatchingEntropy.Net.Map.exact_loss`](formal/Article/Project.lean#L138)
- [`MatchingEntropy.Net.Map.W_le`](formal/Article/Charges.lean#L41)
- [`MatchingEntropy.Net.reduce`](formal/Article/Complete.lean#L72)

## Orders two and four

- [`MatchingEntropy.Net.small`](formal/Article/Small.lean#L67)
- [`MatchingEntropy.potts`](formal/Article/Potts.lean#L28), [`MatchingEntropy.interval`](formal/Article/Potts.lean#L13)

## Zero denominator and limiting ratios

- [`MatchingEntropy.Net.denominator`](formal/Article/Unrooted.lean#L67), [`MatchingEntropy.Net.zero_D`](formal/Article/Unrooted.lean#L41)
- [`MatchingEntropy.Net.cap_limit`](formal/Article/Caps.lean#L65)

## Covariance trace and interior maxima

- [`MatchingEntropy.Net.barrier`](formal/Article/Maximum.lean#L27), [`MatchingEntropy.Net.cannot_max`](formal/Article/Maximum.lean#L63)
- [`MatchingEntropy.Net.forced`](formal/Article/Directions.lean#L67)

## Attainment, optimality and lower witness

- [`MatchingEntropy.Net.extension`](formal/Article/Reduction.lean#L51)
- [`MatchingEntropy.Net.sample_ratio`](formal/Article/Seed.lean#L68)
- [`MatchingEntropy.Net.six_vertex`](formal/Article/Optimum.lean#L53)

## Averaging at fixed order

- [`MatchingEntropy.Net.fixed_order`](formal/Article/Unrooted.lean#L37)

## Two bounds near matching vertices

- [`MatchingEntropy.Net.three_read`](formal/Article/CapEntropy.lean#L40)
- [`MatchingEntropy.Net.cap_six`](formal/Article/NearCaps.lean#L63)
- [`MatchingEntropy.Net.caps`](formal/Article/Caps.lean#L41), [`MatchingEntropy.Net.tip`](formal/Article/Caps.lean#L58)

## Outside mass and denominator estimates

- [`MatchingEntropy.Net.near_one`](formal/Article/OffCaps.lean#L23), [`MatchingEntropy.Net.W_max`](formal/Article/OffCaps.lean#L15)

## Absolute gap on the truncated set

- [`MatchingEntropy.Net.six_bound`](formal/Article/Quantitative.lean#L48), [`MatchingEntropy.Net.absolute`](formal/Article/Quantitative.lean#L39), [`MatchingEntropy.Net.big_gap`](formal/Article/Quantitative.lean#L18)

## Universal coefficient and averaging

- [`MatchingEntropy.Net.explicit_bound`](formal/Article/Quantitative.lean#L59)
- [`MatchingEntropy.Net.unrooted`](formal/Article/Unrooted.lean#L26)

## Relative punctured neighbourhoods

- [`MatchingEntropy.Net.near_vertex`](formal/Article/Strict.lean#L21), [`MatchingEntropy.Net.ratio_limsup`](formal/Article/Strict.lean#L37)

## Strict inequality on simple graphs

- [`MatchingEntropy.Net.strict_at_nonvertex`](formal/Article/Strict.lean#L8)

## Compactness and the two quantitative gaps

- [`MatchingEntropy.Net.truncated`](formal/Article/Strict.lean#L50), [`MatchingEntropy.Net.compact_truncated`](formal/Article/Strict.lean#L53), [`MatchingEntropy.Net.uniform_truncated`](formal/Article/Strict.lean#L59), [`MatchingEntropy.Net.truncated_bounds`](formal/Article/Strict.lean#L77)

## Explicit unrooted improvement

- [`MatchingEntropy.Net.explicit_average`](formal/Article/Strict.lean#L14)
