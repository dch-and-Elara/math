# Hypotheses used from the literature

[Paper 12, version 4](paper/paper.pdf) · [Lean entry points](THEOREMS.md)

The three identifications below are checked against the cited literature. The Lean proofs use explicit hypotheses on the corresponding finite families. None of the identifications is added as a Lean axiom.

## Sections 1 and 2 · Determinants

The product case with two factors recovers the linear Kneser theorem of [Hou, Leung and Xiang](https://doi.org/10.1006/jnth.2002.2793) and [Bachoc, Serra and Zémor](https://doi.org/10.1007/s00493-016-3529-0) for finite-degree extensions. The [proof of Theorem 2](formal/Wild/Stabilizer.lean) allows dependent coordinates and does not assume the product inequality.

## Section 9.2 · Linear projections

The [projection bound](formal/Extension/Projection.lean) holds over any field. Characteristic zero enters below in the geometric realization of multiprojective projection ranks.

## Section 9.3 · Mixed volumes

[Castillo, Cid-Ruiz, Li, Montaño and Zhang, §6.4, Theorem 6.9](https://arxiv.org/pdf/2005.07808#page=24) gives the positivity criterion for a tuple of convex bodies in real dimension $d$. We take nonempty compact convex sets $A_i$ in $\mathbb R^d$ whose total Minkowski sum has affine dimension $d$. Individual summands may have smaller dimension. The variables scaling the sets are nonnegative.

* The indices are nonnegative integers with total $d$. The coefficient at $a$ is the mixed volume in the cited normalization multiplied by $d!/\prod_i a_i!>0$.
* For every subfamily $J$, the test is $a(J)\le \dim_{\rm aff}\sum_{i\in J} A_i$. This is exactly the constraint in Theorem 13. The empty sum is a point. The full-dimension condition identifies the degree with the total rank.
* The [direction spaces](formal/Extension/Directions.lean) and [independent chords](formal/Extension/Chords.lean) implement these same rank inequalities. Grouping positive coefficients cannot cancel terms. A lower-dimensional total sum in a larger ambient space would have zero ambient volume, so that substitution is excluded.

## Section 9.3 · Multiprojective multidegrees

[Theorem A](https://arxiv.org/pdf/2005.07808#page=2) is applied to an irreducible closed variety $X$ in a finite product of projective spaces. We count hyperplanes imposed in each factor, so $\sum_i a_i=\dim X$. The single top-dimensional component is $X$ itself. Its projection ranks $f(J)=\dim\pi_J(X)$ therefore work simultaneously for every $J$. Combining separate maxima from components of a reducible scheme would not justify this inference.

[Theorem C and Theorem 5.5](https://arxiv.org/pdf/2005.07808#page=19) supply the second step. In characteristic zero the Chow rank function has a realization by subspaces over a characteristic-zero field. Thus the [linear profile bound](formal/Extension/Geometry.lean) applies. We assume an algebraically closed base field of characteristic zero. We use no assertion of such representability in positive characteristic. The projections of $X$ need not themselves be linear maps.

## Section 10 · Lorentzian polynomials

[Brändén and Huh, Theorem 2.25 and the discussion before Corollary 2.31](https://arxiv.org/pdf/1902.03719#page=24) give M-convexity of the exponent support. The [exchange definition on page 9](https://arxiv.org/pdf/1902.03719#page=9) gives the one-sided unit transfer used by [HomogeneousMConvex](formal/Extension/Convex.lean).

The polynomial is nonzero, homogeneous, in finitely many variables and has nonnegative real coefficients. Its support is nonempty, every exponent has the prescribed degree and grouping equal weights leaves precisely the image of the support. We apply [Theorem 16](formal/Extension/PolynomialBound.lean) using the copy matroid. M-convexity alone supplies no linear representation. The unrestricted assertion has cutoff six. Higher cutoffs require the factorial map to be injective on the stabilizer quotient, and the full-bound cases have their stated extra hypotheses.

## Other proof inputs

* Section 6 uses a common quotient in every block. Its finite nonempty sumsets have aperiodic sum. The aperiodic Kneser bound follows here from the free matroid case of Theorem 1. [Block proof](formal/Extension/Blocks.lean)
* The rank-three and arbitrary-rank statements of [Paper 14](https://doi.org/10.5281/zenodo.25658913) are included in the local build. The small-rank case is applied after trimming. The factorial condition is on the actual quotient. [Reduction](formal/Extension/Unrestricted.lean)
* Section 9 uses [Rado’s theorem](https://doi.org/10.1093/qmath/os-13.1.83) with a finite request family and a finite column matroid. The requests from any set of groups $J$ number at most $a(J)\le f(J)$, the rank of their candidate union. The [independent representative lemma](formal/Extension/Transversal.lean) is proved inside the project.
* [Liu, Oki and Xu](https://arxiv.org/abs/2610.32798) discuss proximity for a single label per element and a finite forbidden set. Their result is cited for comparison in Section 7.1. The list-weighted optimal-face bound has its own [proof](formal/Extension/Optimum.lean).
* Section 2 cites [Bachoc, Serra and Zémor](https://arxiv.org/abs/1510.01354) for the two-factor linear Kneser inequality. The [determinant-space theorem](formal/Wild/Stabilizer.lean) has its own proof, including the inseparable case.
