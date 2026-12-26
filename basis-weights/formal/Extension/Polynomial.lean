import Extension.Convex
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-! Group weights on `MvPolynomial` variables and the support of the resulting group algebra element. -/

open scoped BigOperators

namespace SS3

variable {ι R G : Type*} [CommSemiring R] [AddCommGroup G]

/-- The support of a multivariate polynomial, viewed as ordinary exponent vectors. -/
def polynomialExponentSupport (p : MvPolynomial ι R) : Set (ι → ℕ) :=
  (fun d : ι →₀ ℕ => (d : ι → ℕ)) '' (p.support : Set (ι →₀ ℕ))

/-- Send a monomial to the group element with weight equal to the weighted sum of
its exponents, retaining its coefficient in the group algebra. -/
noncomputable def polynomialGroupGrade (w : ι → G) : MvPolynomial ι R →+* AddMonoidAlgebra R G :=
  AddMonoidAlgebra.mapDomainRingHom R (Finsupp.weight w)

/-- The coefficient at `g` is the sum of the original coefficients over the weight fibre. -/
theorem polynomialGroupGrade_coeff [DecidableEq G] (p : MvPolynomial ι R) (w : ι → G) (g : G) :
    (polynomialGroupGrade w p).coeff g =
      ∑ d ∈ p.support.filter (fun d => Finsupp.weight w d = g), p.coeff d := by
  change Finsupp.mapDomain (Finsupp.weight w) (AddMonoidAlgebra.coeff p) g = _
  rw [Finsupp.mapDomain_apply, MvPolynomial.sum_def]
  simp only [Finsupp.single_apply, ← Finset.sum_filter]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext d
  simp only [Finset.mem_filter, eq_comm (a := g)]

variable [PartialOrder R] [IsOrderedAddMonoid R]

/-- Nonnegative coefficients do not cancel when several monomials have the same weight. -/
theorem polynomialGroupGrade_support [DecidableEq G] {p : MvPolynomial ι R}
    (hp : ∀ d, 0 ≤ p.coeff d) (w : ι → G) :
    (polynomialGroupGrade w p).coeff.support = p.support.image (Finsupp.weight w) := by
  have hp' : 0 ≤ AddMonoidAlgebra.coeff p := fun d => hp d
  change (Finsupp.mapDomain (Finsupp.weight w) (AddMonoidAlgebra.coeff p)).support = _
  rw [Finsupp.support_mapDomain_of_nonneg hp', MvPolynomial.finsupp_support_eq_support]

/-- The group-graded support is the image of the ordinary exponent support under weighted sum. -/
theorem polynomialGroupGrade_support_eq_image [Fintype ι] {p : MvPolynomial ι R}
    (hp : ∀ d, 0 ≤ p.coeff d) (w : ι → G) :
    ((polynomialGroupGrade w p).coeff.support : Set G) =
      (fun a => ∑ i, a i • w i) '' polynomialExponentSupport p := by
  classical
  rw [polynomialGroupGrade_support hp, Finset.coe_image, polynomialExponentSupport, Set.image_image]
  simp only [Finsupp.weight_eq_sum]

omit [PartialOrder R] [IsOrderedAddMonoid R] in
/-- Nonzero homogeneous polynomials supply the nonemptiness and degree fields of
`HomogeneousMConvex`; exchange is imposed on their actual exponent support. -/
theorem polynomialExponentSupport_homogeneousMConvex [Fintype ι] {p : MvPolynomial ι R} {r : ℕ}
    (hp : p ≠ 0) (hhom : p.IsHomogeneous r)
    (hex : ∀ ⦃a b⦄, a ∈ polynomialExponentSupport p → b ∈ polynomialExponentSupport p →
      ∀ i, b i < a i → ∃ j, a j < b j ∧ mConvexTransfer a i j ∈ polynomialExponentSupport p) :
    HomogeneousMConvex (polynomialExponentSupport p) r where
  nonempty := (MvPolynomial.support_nonempty.mpr hp).to_set.image _
  degree := by
    rintro _ ⟨d, hd, rfl⟩
    have h := hhom (MvPolynomial.mem_support_iff.mp hd)
    simpa only [Finsupp.weight_eq_sum, Pi.one_apply, smul_eq_mul, mul_one] using h
  exchange := hex

/-- For a nonnegative homogeneous M-convex polynomial, its group-graded support is
exactly the basis-sum set of its copy matroid with inherited weights. -/
theorem polynomialGroupGrade_support_eq_basisSums [Fintype ι] {p : MvPolynomial ι R} {r : ℕ}
    (hp : ∀ d, 0 ≤ p.coeff d) (hF : HomogeneousMConvex (polynomialExponentSupport p) r)
    (w : ι → G) :
    ((polynomialGroupGrade w p).coeff.support : Set G) =
      basisSums (convexCopyMatroid hF) (fun e => w e.1) :=
  (polynomialGroupGrade_support_eq_image hp w).trans (convexCopyMatroid_basisSums hF w).symm

end SS3
