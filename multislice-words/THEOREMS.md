# Theorem index · Paper 22

[Minimum words on multislices over arbitrary abelian groups](paper/paper.pdf)

The tables group the proof by mathematical topic. Each name links to the Lean source. The [signature table](verification/statements.tsv) gives the exact types, including hypotheses and type classes. [Audit.lean](formal/Audit.lean) checks selected statements in a separate file.

Coefficients in the support and equality statements belong to an additive abelian group. The separate result on permutation-matrix polynomials and hook checks specifies its own ring hypotheses. The classification concerns minimum nonzero words.

## Three codes and inclusions

- [`Multislice.ACode`](formal/Article/Codes.lean#L29), [`Multislice.BCode`](formal/Article/Codes.lean#L33), [`Multislice.CCode`](formal/Article/Codes.lean#L12), [`Multislice.a_to_b`](formal/Article/Codes.lean#L77), [`Multislice.b_to_c`](formal/Article/Codes.lean#L87)

## Movable position and support lower bound

- [`Multislice.H9`](formal/Article/Distance.lean#L79), [`Multislice.movable`](formal/Article/Distance.lean#L26), [`Multislice.weight`](formal/Article/Distance.lean#L48)

## Feasibility and the common minimum

- [`Multislice.all_codes`](formal/Article/Dominance.lean#L46)
- [`Multislice.criterion`](formal/Article/Minimum.lean#L54), [`Multislice.minimum`](formal/Article/Minimum.lean#L43)

## Compression and the fixed-position obstruction

- [`Multislice.compression`](formal/Article/Pin.lean#L43)
- [`Multislice.not_last`](formal/Article/Special.lean#L52)

## Binary projections and two-torsion

- [`Multislice.Tail.cube`](formal/Article/Cube.lean#L25)
- [`Multislice.Cube.linear`](formal/Article/BinaryForms.lean#L44)
- [`Multislice.Cube.one_form`](formal/Article/Derivative.lean#L63)
- [`Multislice.Tail.pair`](formal/Article/TwoSwap.lean#L25)

## Peeling and repeated maxima

- [`Multislice.Valid.peel`](formal/Article/Peel.lean#L78)
- [`Multislice.Stage.repeated`](formal/Article/Repeated.lean#L72)

## Conditional alphabets and pivot exchange

- [`Multislice.Top.hole`](formal/Article/Holes.lean#L79)
- [`Multislice.Change.exchange`](formal/Article/PivotExchange.lean#L23)
- [`Multislice.Change.single_block`](formal/Article/OneBlock.lean#L65)
- [`Multislice.Top.reassemble`](formal/Article/Reassemble.lean#L49)

## Equality classification and the anchor value

- [`Multislice.H10`](formal/Article/Listing.lean#L83), [`Multislice.H10_backward`](formal/Article/Listing.lean#L76)
- [`Multislice.H10_forward`](formal/Article/Necessity.lean#L40)
- [`Multislice.unique_anchor`](formal/Article/Minimum.lean#L70)

## Nonelementary supports and thresholds

- [`Multislice.H11`](formal/Article/Thresholds.lean#L43)
- [`Multislice.regular_exception`](formal/Article/Special.lean#L32), [`Multislice.saturated_shape`](formal/Article/Special.lean#L46)

## Integral lifting and the two-torsion gap

- [`Multislice.H11a`](formal/Article/Thresholds.lean#L60)
- [`Multislice.integer_iff`](formal/Article/Lift.lean#L88)

## List constraints with a fixed word

- [`Multislice.H11b`](formal/Article/Lists.lean#L86), [`Multislice.Packing`](formal/Article/Lists.lean)

## Hook checks, degree and dimension

- [`Multislice.Hook.H12`](formal/Article/MatrixEval.lean#L88), [`Multislice.Hook.field_dimension`](formal/Article/MatrixEval.lean#L91)
- [`Multislice.Hook.split`](formal/Article/Triangular.lean#L76)

## Saturation, direct summands and contents

- [`Multislice.saturatedSpan`](formal/Article/Integral.lean#L14), [`Multislice.saturated_free`](formal/Article/Integral.lean#L26), [`Multislice.saturated_summand`](formal/Article/Integral.lean#L38), [`Multislice.pure_direct_summand`](formal/Article/Integral.lean#L65), [`Multislice.componentMap`](formal/Article/Integral.lean#L69), [`Multislice.whole`](formal/Article/Integral.lean#L75), [`Multislice.piece_le`](formal/Article/Integral.lean#L79), [`Multislice.project_whole`](formal/Article/Integral.lean#L84), [`Multislice.content_saturation`](formal/Article/Integral.lean#L102), [`Multislice.extension_eq`](formal/Article/Integral.lean#L126)

## Conjugate-partition product identity

- [`Multislice.conjugate_price`](formal/Article/Integral.lean#L139)

## Binary masks, parity and patterns

- [`Multislice.Binary.flag_onto`](formal/Article/Rebase.lean#L18), [`Multislice.Binary.mask_value`](formal/Article/Rebase.lean#L49), [`Multislice.Binary.spanning_coordinates`](formal/Article/Rebase.lean#L68), [`Multislice.Binary.pattern_of_spanning`](formal/Article/Rebase.lean#L103), [`Multislice.Binary.mask_roundtrip`](formal/Article/Rebase.lean#L158), [`Multislice.Binary.pattern_dual`](formal/Article/Rebase.lean#L174)

## Ordered monomials and the ring-valued splitting

- [`Multislice.Hook.wordValue`](formal/Article/Ordered.lean#L11), [`Multislice.Hook.word_eval`](formal/Article/Ordered.lean#L14), [`Multislice.Hook.ordered`](formal/Article/Ordered.lean#L23), [`Multislice.Hook.H12_ordered`](formal/Article/Ordered.lean#L26)
- [`Multislice.Hook.equality`](formal/Article/Triangular.lean#L81)
