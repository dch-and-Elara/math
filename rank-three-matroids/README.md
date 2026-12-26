# The Schrijver–Seymour inequality in rank three and bounds in arbitrary rank

Chuhang Ding · Peking University · 26 December 2026 · [DOI 10.5281/zenodo.25658913](https://doi.org/10.5281/zenodo.25658913)

[Paper (PDF)](paper/paper.pdf) · [Typst source](paper/paper.typ) · [Lean project](formal/) · [Audit](verification/Audit.txt) · [Kernel replay](verification/Replay.txt) · [BibTeX](../preprints-11-14.bib)

Let $S$ be the set of attainable basis sums, $H$ its stabilizer and $d(H)$ the sum of the ranks of the quotient fibres minus the rank of the matroid. For finite matroids of rank at most three and finite nonempty weight lists in any abelian group, the full bound is $|S/H| \ge 1+d(H)$. In arbitrary rank, if multiplication by $(p-1)!$ is injective on the quotient for an integer $p \ge 2$, then

$$|S/H| \ge \min\{1+d(H), p(p+1)+1\}.$$

For single weights this proves the full bound in corank at most six, or at most twelve in the absence of involutions. The paper also treats forbidden sums and disjoint realizations of prescribed targets.

## Theorem index

The declaration names are in the `SS3` namespace. The [definitions](formal/SS3/Defs.lean) use the actual stabilizer of the full sumset.

| Statement | Lean declaration and source |
| --- | --- |
| A · Rank at most three | [list_weight_bound](formal/SS3/Theorem.lean) for a finite group even with empty lists and [rank_three_abelian](formal/Apps/Ambient.lean) for arbitrary abelian groups with finite nonempty lists |
| B · Structure of a failure over a finite group | [localized_failure](formal/Apps/Localization.lean), [obstruction_of_failure](formal/Apps/Shape.lean), [TwoCosets.strict_size](formal/Apps/Strict.lean) |
| C · Arbitrary rank | [torsion_gap_quotient and bound_torsion_free](formal/Apps/TorsionGap.lean), [minFac_bound](formal/Apps/PrimeGap.lean) |
| Corollaries 7–9 | [Weak Sidon sets](formal/Apps/Shape.lean), [subgroup criterion](formal/Apps/Proper.lean), [corank and counterexample size](formal/Apps/TorsionGap.lean), [symmetric_singleton_bound](formal/Apps/Corank.lean) |
| Corollary 10 · Direct sums | [StableFamily.sigma](formal/Apps/Assembly.lean), [StableFamily.corank_six](formal/Apps/TorsionGap.lean), [characteristic-zero realizations](formal/Apps/Represented.lean) |
| Theorem 11 · Forbidden sets | [many_outside, many_outside_small and outside_weakSidon](formal/Apps/Avoidance.lean) |
| Theorem 12 · Prescribed sums | [Deletion resilience](formal/Apps/Resilience.lean), [disjoint element-label pairs](formal/Apps/Packing.lean), [element-disjoint bases](formal/Apps/BasePacking.lean) |

## Reproduction

From this directory, with Typst, elan and Lake available, run

```text
typst compile paper/paper.typ
cd formal
lake exe cache get
lake build Apps
lake env lean -j1 AppsAudit.lean
lake env lean -j1 --run Replay.lean ../verification/Modules.txt
```

The [project](formal/lakefile.toml) pins Lean and Mathlib 4.37.1. The first Lake build needs access to the pinned dependencies. The project includes 18 support modules from the [representable case](../basis-weights/README.md) so that it builds independently. Those copies count as separate tracked paths in the repository inventory.

## Recorded results

The [clean build](verification/Build.txt) covered 128 proof modules. The [axiom audit](verification/Audit.txt) and [kernel replay](verification/Replay.txt) covered 1,114 declarations. No executable companions were skipped. The [module counts](verification/Counts.txt) include 945 theorem declarations, obtained by filtering stored constants for Lean's theorem tag. Including the two verification programs, the project has 130 Lean files and 10,956 physical lines. See [source digests](verification/verified.json) and the [file manifest](SHA256SUMS.txt).

The [archived preprint](https://doi.org/10.5281/zenodo.25658913) is licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). See the [AI contribution disclosure](../AI_DISCLOSURE.md).
