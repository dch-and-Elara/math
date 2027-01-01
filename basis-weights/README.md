# Determinant spaces and the Schrijver–Seymour inequality for representable matroids

Chuhang Ding · Peking University · 2 January 2027 · **Revised manuscript**

[Revised PDF](paper/revision/Manuscript.pdf) · [LaTeX and bibliography](paper/revision/) · [Proof sources](formal/) · [Replay list](verification/Modules.txt)

[Version 4 PDF](paper/paper.pdf) · [Zenodo v4](https://doi.org/10.5281/zenodo.25867899) · [Version 3](https://doi.org/10.5281/zenodo.25866615) · [Version 2](https://doi.org/10.5281/zenodo.25661254) · [First edition](https://doi.org/10.5281/zenodo.25656108) · [All versions](https://doi.org/10.5281/zenodo.25656106) · [BibTeX](../preprints-11-14.bib) · [Typst for v4](paper/paper.typ)

The first two theorems give stabilizer inequalities for basis sums and determinant spaces. A graded rational function field connects them without any restriction on the characteristic.

**Theorem 1 · Basis sums.** A finite matroid of rank $r$ has finite nonempty weight lists in an abelian group. Let $S$ be its attainable basis sums and $H$ their stabilizer. For each coset $C$ modulo $H$ let $u_C$ and $l_C$ be the maximum and minimum occurrences of that colour on a labelled basis. For a representation over **any field**, even when the characteristic divides the order of a finite label group, we obtain

$$|S| \ge |H|\left(1+\max\left\lbrace \sum_C u_C-r,\quad r-\sum_C l_C \right\rbrace\right).$$

The first term gives the Schrijver–Seymour stabilizer inequality of Theorem 1. Theorem 4 adds the second term by duality. On a family of cycles the second term raises the bound from three to the exact value $n$.

**Theorem 2 · A linear Kneser inequality for determinants.** Let $L/K$ be a finite-degree field extension, possibly inseparable. For a $K$-subspace $V$ of $L^r$ with $r\ge 1$, let $D$ be the $K$-span of determinants of $r$ vectors in $V$ and $F$ its stabilizer field. Then

$$\dim_F D \ge \dim_F \langle V \rangle_F - r + 1.$$

Taking $V$ to be a product of subspaces recovers the linear Kneser bound. The [sharp example over the four-element field](formal/Example.lean) shows why the coordinate projections alone cannot determine $D$.

### What the revision adds

* **Prescribed determinant spaces (§1.2).** For each subspace $D$ with stabilizer field $F$, the maximum of $\dim_K V$ subject to $D(V)=D$ is $\dim_K D+(r-1)[F:K]$. Every maximizer is $F$-linear. The product $D\times F^{r-1}$ attains the maximum. [Lean proof](formal/Wild/Prescribed.lean)
* **Purely inseparable examples (§1.3).** For every prime $p\ge 5$, take $L=\mathbb F_p(t)$ and $K=\mathbb F_p(t^p)$. In rank two use the graph of the second derivative. Adjoining $r-2$ coordinates in $K$ gives a maximizer for every $r\ge 2$. Its determinant space is a hyperplane. In every $L$-basis the product of its projections has determinant space $L$. [Lean theorem](formal/Wild/AllRanks.lean#L74)

The Zenodo DOI above identifies version 4. The additions are in this repository revision.

### Applications

* **Finite geometry.** Under any injective labelling of the nonzero vectors of a prime-field vector space of dimension $r$ by an abelian group of the same order as the space, basis sums miss at most $r$ elements.
* **Finite groups.** The rank tests in §6.3 identify the quotients needed to recover every attainable sum. For each retained quotient of order $m$ it suffices to test a translated target on a minor of at most $2(m-2)$ elements. Lean proves the exact test and size bound. The paper gives the enumeration cost separately.
* **Applications.** These include prescribed sums at minimum cost, multiplicities, disjoint bases, linear rank profiles and graded polynomial supports. The hypotheses for general matroids and M-convex supports remain distinct.

## Theorem index

[Statements.lean](formal/Extension/Statements.lean) states the two bounds in the signed form of equations (2) and (3), and the strict inclusion after every change of basis in §1.3. [Boundary.lean](formal/Wild/Boundary.lean) checks what happens to the graph in characteristics two and three. For the four-element field, [detSpace](formal/Example.lean#L70) gives the space and [exact_scalar_field](formal/Example.lean#L127) its stabilizer.

[All 113 selected declarations with source lines](THEOREMS.md) · [Hypotheses used from the literature](REFERENCES.md)

| Paper | Lean entry points |
| --- | --- |
| §§1–4 · Main theorems | [All fields](formal/Weights/MatrixInput.lean#L171) · [determinant spaces](formal/Wild/Stabilizer.lean) · [prime fields](formal/Wild/Points.lean) |
| §§1.2–1.3 · Equality | [Prescribed space](formal/Wild/Prescribed.lean) · [Extension and derivation](formal/Wild/RationalDiff.lean) · [Line bound](formal/Wild/Wronskian.lean) · [All ranks](formal/Wild/AllRanks.lean) |
| §5 · Two-sided bound | [Copies and duality](formal/Extension/TwoSided.lean) · [cycle example](formal/Extension/ExampleCycle.lean) |
| §6 · Summands and minors | [Small minors](formal/Wild/Small.lean) · [Block tests](formal/Extension/Specializations.lean) · [exact count vectors](formal/Extension/TrimMinor.lean) · [arbitrary matroids](formal/Extension/Unrestricted.lean) |
| §7 · Optimal bases | [Optimal face](formal/Extension/Optimum.lean) · [forbidden sets](formal/Extension/AvoidOpt.lean) · [spanning trees](formal/Extension/GraphicCost.lean) |
| §8 · Multiplicities | [Deletion resilience](formal/Extension/Survival.lean) · [cut test](formal/Extension/TreeCounts.lean) · [exponential bound](formal/Extension/Consequences.lean) |
| §9 · Subspaces and matrices | [Rank profiles](formal/Extension/Geometry.lean) · [positive semidefinite pencils](formal/Extension/PencilProfile.lean) · [chords](formal/Extension/Chords.lean) · [projections](formal/Extension/Projection.lean) |
| §10 · M-convex support | [Polynomial bounds](formal/Extension/PolynomialBound.lean) |

## Reproduction

For the revised manuscript run `tectonic Manuscript.tex` in [paper/revision](paper/revision/). To rebuild the archived v4 PDF instead, run `typst compile paper/paper.typ` in this directory.

With Python 3.9 or newer, use `python3 verify.py --hash-only` here to check the hashes and recorded module coverage offline. Run `python3 verify.py` for the full build, audit and replay with elan, Git and Lake. To run the Lean steps directly, use the commands below.

~~~text
cd formal
lake exe cache get
lake build Extension
lake env lean -j1 Verify.lean
lake env lean -j1 --run Replay.lean ../verification/Modules.txt
~~~

Run the replay in the `formal` directory. It rejects any list missing proof sources or listing extra modules. The final line should read `KERNEL REPLAY FINISHED 212 modules 2354 declarations`.

The [standalone project](formal/Extension.lean) pins Lean and Mathlib 4.37.1. It includes the necessary proofs from the [first edition](../shared/control-and-combinatorics/) and [Paper 14](../rank-three-matroids/). No other local proof project is needed. From the parent directory run `python check_release_hashes.py` to check repository manifests.

## Recorded results

The [incremental Lake build](verification/Lake.txt) used pinned dependencies. The [module list with source hashes](verification/Build.txt) covers all 212 proof modules. The [axiom audit](verification/Audit.txt) and [kernel replay](verification/Replay.txt) cover all 2,354 project declarations, including 1,983 theorem records. No executable companions were skipped. The dependencies use only propositional extensionality, classical choice and quotient soundness.

Including the two verification programs, the project contains 214 Lean files and 19,936 physical lines. The Wild directory contains 27 modules and 2,656 lines. The Extension modules account for 55 files and 5,866 lines. See [recorded counts](verification/verified.json) and [checksums](SHA256SUMS.txt).

The Zenodo v4 preprint is licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). See the [AI disclosure](../AI_DISCLOSURE.md).
