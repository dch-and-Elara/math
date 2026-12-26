# The Schrijver–Seymour inequality for representable matroids

Chuhang Ding · Peking University · 26 December 2026 · **Version 2**

[Preprint](paper/paper.pdf) · [Zenodo v2](https://doi.org/10.5281/zenodo.25661254) · [First edition](https://doi.org/10.5281/zenodo.25656108) · [All versions](https://doi.org/10.5281/zenodo.25656106) · [BibTeX](../preprints-11-14.bib) · [Typst](paper/paper.typ)

A finite matroid of rank $r$ has finite nonempty weight lists in an abelian group. Let $S$ be its attainable basis sums and $H$ their stabilizer. For each coset $C$ modulo $H$ let $u_C$ and $l_C$ be the maximum and minimum occurrences of that colour on a labelled basis. For a characteristic-zero representation we obtain

$$|S| \ge |H|\left(1+\max\left\lbrace \sum_C u_C-r,\quad r-\sum_C l_C \right\rbrace\right).$$

The first term recovers the first edition. On a family of cycles the second raises the bound from three to the exact value $n$. Version 2 treats local torsion tests in positive characteristic, a reduction by minors, labels at global minimum cost, multiplicity and packing, and graded polynomial supports.

## Theorem index

[All 79 selected declarations with source lines](THEOREMS.md) · [Hypotheses used from the literature](REFERENCES.md)

| Paper | Lean entry points |
| --- | --- |
| §§1–4 · Matrix theorem | [Arbitrary matrices](formal/Weights/MatrixInput.lean) and [dimension bound](formal/Determinant/BaseChange.lean) |
| §5 · Two-sided bound | [Copies and duality](formal/Extension/TwoSided.lean) · [cycle example](formal/Extension/ExampleCycle.lean) |
| §6 · Summands and minors | [Block tests](formal/Extension/Specializations.lean) · [exact count vectors](formal/Extension/TrimMinor.lean) · [arbitrary matroids](formal/Extension/Unrestricted.lean) |
| §7 · Optimal bases | [Optimal face](formal/Extension/Optimum.lean) · [forbidden sets](formal/Extension/AvoidOpt.lean) · [spanning trees](formal/Extension/GraphicCost.lean) |
| §8 · Multiplicities | [Deletion resilience](formal/Extension/Survival.lean) · [cut test](formal/Extension/TreeCounts.lean) · [exponential bound](formal/Extension/Consequences.lean) |
| §9 · Subspaces and matrices | [Rank profiles](formal/Extension/Geometry.lean) · [positive semidefinite pencils](formal/Extension/PencilProfile.lean) · [chords](formal/Extension/Chords.lean) · [projections](formal/Extension/Projection.lean) |
| §10 · M-convex support | [Polynomial bounds](formal/Extension/PolynomialBound.lean) |

## Reproduction

From this directory with Typst, elan and Lake installed, run

~~~text
typst compile paper/paper.typ
cd formal
lake exe cache get
lake build Extension
lake env lean -j1 Verify.lean
lake env lean -j1 --run Replay.lean ../verification/Modules.txt
~~~

The [standalone project](formal/Extension.lean) pins Lean and Mathlib 4.37.1. It includes the necessary proofs from the [first edition](../shared/control-and-combinatorics/) and [Paper 14](../rank-three-matroids/). No other local proof project is needed. From the parent directory run `python check_release_hashes.py` to check repository manifests.

## Recorded results

The [direct build](verification/Build.txt) and [Lake build](verification/Lake.txt) gave matching [axiom audits](verification/Audit.txt) and [kernel replays](verification/Replay.txt). All 1,936 declarations in 183 proof modules were replayed, including 1,640 theorem declarations. No executable companions were skipped. The dependencies use only propositional extensionality, classical choice and quotient soundness.

Including the two verification programs, the project contains 185 Lean files and 16,982 physical lines. The extension accounts for 54 of those files and 5,796 lines. The remaining proof modules are reused. See [recorded counts](verification/verified.json) and [checksums](SHA256SUMS.txt).

The preprint is licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). See the [AI disclosure](../AI_DISCLOSURE.md).
