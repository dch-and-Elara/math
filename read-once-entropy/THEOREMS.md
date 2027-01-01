# Theorem index · Paper 25

[Sharp local Fourier entropy loss in read-once Boolean formulas](paper/paper.pdf)

The tables group the proof by mathematical topic. Each name links to the Lean source. The [signature table](verification/statements.tsv) gives the exact types, including hypotheses and type classes. [Audit.lean](formal/Audit.lean) checks selected statements in a separate file.

The formula uses disjoint inputs at sibling gates. The envelope is sharp in the closure of the attainable endpoint and ratio triples. The global inequality is restricted to read-once AND, OR and NOT formulas.

## Read-once syntax, fair inputs and a distinguished leaf

- [`ReadOnce.Cube.prod`](formal/Article/Cube.lean#L56), [`ReadOnce.Read`](formal/Article/Cube.lean), [`ReadOnce.Read.fixed`](formal/Article/Cube.lean#L114)
- [`ReadOnce.Cut.exists_cut`](formal/Article/Split.lean#L52)

## Walsh pairs and restriction loss

- [`ReadOnce.Cut.two_coefficients`](formal/Article/Pairs.lean#L50), [`ReadOnce.Cut.pairs`](formal/Article/Pairs.lean#L57), [`ReadOnce.Cut.singleton`](formal/Article/Pairs.lean#L71)
- [`ReadOnce.inf_probability`](formal/Article/Influence.lean#L17)

## Gate identities and state update

- [`ReadOnce.entropy_tensor`](formal/Article/Walsh.lean#L101)
- [`ReadOnce.corrected_eq`](formal/Article/Correction.lean#L73)
- [`ReadOnce.gate_left`](formal/Article/Upper.lean#L30), [`ReadOnce.gate_right`](formal/Article/Upper.lean#L35)
- [`ReadOnce.state_neg`](formal/Article/State.lean#L36)

## Scalar calculus and concavity

- [`ReadOnce.deriv_G`](formal/Article/Scalar.lean#L60), [`ReadOnce.increasing`](formal/Article/Scalar.lean#L91)
- [`ReadOnce.deriv_D`](formal/Article/Concavity.lean#L18), [`ReadOnce.tangent`](formal/Article/Concavity.lean#L39)
- [`ReadOnce.growth`](formal/Article/Growth.lean#L24)

## Potential and path comparison

- [`ReadOnce.step_bound`](formal/Article/Barrier.lean#L72)
- [`ReadOnce.valid`](formal/Article/Upper.lean#L39), [`ReadOnce.envelope`](formal/Article/Upper.lean#L65)

## Improper integral and its value

- [`ReadOnce.basel`](formal/Article/Series.lean#L20), [`ReadOnce.derivative_series`](formal/Article/Series.lean#L57)
- [`ReadOnce.diag_integral`](formal/Article/Diagonal.lean#L50), [`ReadOnce.integral_limit`](formal/Article/Diagonal.lean#L70)

## Strict finite upper bound

- [`ReadOnce.strict_upper`](formal/Article/Upper.lean#L80)
- [`ReadOnce.local_sharp`](formal/Article/Main.lean#L44)

## Dyadic realization and sharpness

- [`ReadOnce.dyadic`](formal/Article/Main.lean#L9), [`ReadOnce.sharp_sequence`](formal/Article/Main.lean#L51)
- [`ReadOnce.reachable`](formal/Article/Sharp.lean#L60)
- [`ReadOnce.sharp_constant`](formal/Article/Surface.lean#L99)

## Restriction induction and the global bound

- [`ReadOnce.total_fix`](formal/Article/Restriction.lean#L41)
- [`ReadOnce.global_fei`](formal/Article/Global.lean#L9)

## Upper envelope in the closure

- [`ReadOnce.exact_surface`](formal/Article/Surface.lean#L69), [`ReadOnce.upper_closure`](formal/Article/Surface.lean#L55), [`ReadOnce.exact_approx`](formal/Article/Surface.lean#L26)

## Positive deficit and escape

- [`ReadOnce.quantitative`](formal/Article/Upper.lean#L70)
- [`ReadOnce.uniform_gap`](formal/Article/Escape.lean#L8), [`ReadOnce.vanishing`](formal/Article/Escape.lean#L41)

## Finite paths and the exact loss

- [`ReadOnce.toll_exact`](formal/Article/Path.lean#L10), [`ReadOnce.Axis`](formal/Article/Path.lean), [`ReadOnce.actual_path`](formal/Article/Path.lean#L53), [`ReadOnce.loss_as_path`](formal/Article/Path.lean#L78), [`ReadOnce.Axis.control`](formal/Article/Path.lean#L97)

## Partial derivatives on the diagonal and off it

- [`ReadOnce.tail_deriv_closed`](formal/Article/Potential.lean#L9), [`ReadOnce.partial_cont`](formal/Article/Potential.lean#L46), [`ReadOnce.V_deriv`](formal/Article/Potential.lean#L62), [`ReadOnce.V_inequality`](formal/Article/Potential.lean#L87), [`ReadOnce.partial_original`](formal/Article/Potential.lean#L93), [`ReadOnce.diagonal_partial`](formal/Article/Potential.lean#L114)

## Piecewise smooth paths and the chain rule

- [`ReadOnce.along`](formal/Article/Curves.lean#L9), [`ReadOnce.Segment`](formal/Article/Curves.lean#L61), [`ReadOnce.segment_bound`](formal/Article/Curves.lean#L71), [`ReadOnce.Piecewise`](formal/Article/Curves.lean), [`ReadOnce.Piecewise.bound`](formal/Article/Curves.lean#L106)

## Original normalization, endpoint closure and deficit

- [`ReadOnce.integral_original`](formal/Article/Original.lean#L14), [`ReadOnce.original_limit`](formal/Article/Original.lean#L25), [`ReadOnce.endpoint_identity`](formal/Article/Original.lean#L30), [`ReadOnce.printed_surface`](formal/Article/Original.lean#L41), [`ReadOnce.printed_gap`](formal/Article/Original.lean#L47)
