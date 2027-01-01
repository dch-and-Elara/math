# Theorem index · Paper 24

[Dimension divisibility for optimal quantum colorings of orthogonality graphs](paper/paper.pdf)

The tables group the proof by mathematical topic. Each name links to the Lean source. The [signature table](verification/statements.tsv) gives the exact types, including hypotheses and type classes. [Audit.lean](formal/Audit.lean) checks selected statements in a separate file.

The model uses finite-dimensional complex Hermitian projections summing to the identity at each vertex. Zero projections are permitted. The dimension statement applies to this model and to the specified range of graph orders.

## Sign vectors and projective colorings

- [`OrthoColor.sign_bijective`](formal/Article/Cube.lean#L23)
- [`OrthoColor.projective_iff`](formal/Article/Main.lean#L23)

## Optimal dimensions

- [`OrthoColor.dimension_theorem`](formal/Article/Main.lean#L69), [`OrthoColor.optimal`](formal/Article/Main.lean#L64), [`OrthoColor.least`](formal/Article/Main.lean#L53)

## Balanced-step spectrum

- [`OrthoColor.eigenvector`](formal/Article/Levels.lean#L13), [`OrthoColor.odd_eig`](formal/Article/Levels.lean#L56), [`OrthoColor.normalized_even`](formal/Article/Levels.lean#L68)
- [`OrthoColor.min_level`](formal/Article/Spectrum.lean#L50), [`OrthoColor.pair_eig`](formal/Article/Spectrum.lean#L10)
- [`OrthoColor.eig_compl`](formal/Article/Walk.lean#L50)

## Spectral equality and matrix energy

- [`OrthoColor.Coloring.total_loss`](formal/Article/Energy.lean#L72)
- [`OrthoColor.Coloring.bound`](formal/Article/Equality.lean#L37), [`OrthoColor.Coloring.equality`](formal/Article/Equality.lean#L49)

## Quadratic expansion on the even class

- [`OrthoColor.Coloring.formula`](formal/Article/Extension.lean#L54), [`OrthoColor.Coloring.full_projection`](formal/Article/Extension.lean#L30)
- [`OrthoColor.Solution.full_edge`](formal/Article/Edges.lean#L71)

## Disjoint-pair products

- [`OrthoColor.Solution.disjoint`](formal/Article/Products.lean#L56)

## Additive decomposition of squares

- [`OrthoColor.Solution.eqn`](formal/Article/Edges.lean)
- [`OrthoColor.Solution.squares`](formal/Article/Sum.lean#L46), [`OrthoColor.Solution.total`](formal/Article/Sum.lean#L68)

## Orthogonal projection blocks

- [`OrthoColor.Solution.blocks`](formal/Article/Blocks.lean#L16), [`OrthoColor.Blocks.idem`](formal/Article/Blocks.lean#L48), [`OrthoColor.Blocks.support`](formal/Article/Blocks.lean#L64), [`OrthoColor.Blocks.left_support`](formal/Article/Blocks.lean#L75)

## Triple-index identities

- [`OrthoColor.Solution.triple`](formal/Article/Products.lean#L65)

## Equal ranks and divisibility

- [`OrthoColor.Blocks.partial_unitary`](formal/Article/Divides.lean#L23), [`OrthoColor.Blocks.trace_rank`](formal/Article/Divides.lean#L41), [`OrthoColor.Blocks.dimension`](formal/Article/Divides.lean#L49), [`OrthoColor.necessary`](formal/Article/Divides.lean#L58)

## Fourier construction, sums and reindexing

- [`OrthoColor.Fourier.coloring`](formal/Article/Fourier.lean#L74)
- [`OrthoColor.Coloring.amplify`](formal/Article/Amplify.lean#L26), [`OrthoColor.sufficient`](formal/Article/Amplify.lean#L33)

## Forbidden intermediate dimensions

- [`OrthoColor.gap`](formal/Article/Main.lean#L79), [`OrthoColor.one_extra`](formal/Article/Main.lean#L89)

## Normalization of the coefficients and blocks

- [`OrthoColor.Solution.unscaled`](formal/Article/Unscaled.lean#L9), [`OrthoColor.Coloring.original_coefficients`](formal/Article/Unscaled.lean#L28), [`OrthoColor.Solution.lemma_two`](formal/Article/Unscaled.lean#L12)
