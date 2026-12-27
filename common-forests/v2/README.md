# Fractional covering gaps for common forests and matroid intersections

Chuhang Ding · Peking University · Paper 13 v2 · 27 December 2026

[PDF](paper/paper.pdf) · [Source](paper/paper.typ) · [Lean statements](../../shared/seven-papers/verification/Statements.md#paper-13-v2-03) · [Verification](../../shared/seven-papers/README.md) · [BibTeX](../../papers-13v2-15-20.bib)

Two labellings of the same simple 2-connected graph with 30 edges each admit a two-forest partition. A common partition needs three forests, while the fractional optimum is $13/7$. The paper also determines an exact common colouring threshold for two simple rationally representable elongations.

Sections 1–5 give the graphic family and the limiting additive gap $11/9$. Sections 6–7 add Theorem 7 and Proposition 8. For the elongations in Theorem 7, $k$ colours suffice exactly when $t\le ka+\lfloor kb/2\rfloor$. The small example gives an upper bound on the size of a witness. No minimality claim is made.

[The first edition](../README.md#theorem-index) remains available under [DOI 10.5281/zenodo.25656139](https://doi.org/10.5281/zenodo.25656139). The DOI identifies the earlier PDF. This revision adds two sections.

## Theorem index

- [`Journal.Forests.commonForestCover`](../../shared/seven-papers/formal/ForestBase/Design/Main.lean)
- [`Seven.Elongation.theorem7`](../../shared/seven-papers/formal/Elongation/Represented.lean)
- [`Journal.Forests.Small.proposition8`](../../shared/seven-papers/formal/Common/Main.lean)
- [`Journal.Forests.Small.Count.orderedG`](../../shared/seven-papers/formal/Common/PartitionNumbers.lean)
- [`Journal.Forests.Small.Count.orderedH`](../../shared/seven-papers/formal/Common/PartitionNumbers.lean)

## Reproduction

From this directory run `typst compile paper/paper.typ` for the PDF and `python paper/forests.py` for the independent finite enumeration. Use Python 3 without optimization. The shared Lean 4.37.1 build assigns 48 modules, 6,231 physical lines and 1,300 Lean theorem declarations to this paper. See the [build and audit instructions](../../shared/seven-papers/README.md#reproduction) and [AI contribution disclosure](../../AI_DISCLOSURE.md).
