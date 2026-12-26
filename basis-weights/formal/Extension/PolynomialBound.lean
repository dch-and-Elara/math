import Extension.Unrestricted
import Extension.ConvexRanks
import Extension.Polynomial

/-! Two-sided bounds expressed using only group degrees on a polynomial support. -/

open Set Journal.Weights
open scoped BigOperators

namespace SS3

variable {ι R G Q : Type*} [Fintype ι] [CommSemiring R] [AddCommGroup G]

/-- The variables with label `g`. -/
noncomputable def polynomialWeightGroup (c : ι → Q) (g : Q) : Finset ι :=
  (Set.toFinite {i | c i = g}).toFinset

/-- All degrees on a weight group among the monomials in the support of `p`. -/
noncomputable def polynomialGroupDegrees (p : MvPolynomial ι R) (c : ι → Q) (g : Q) : Set ℕ :=
  (fun a => ∑ i ∈ polynomialWeightGroup c g, a i) '' polynomialExponentSupport p

/-- Sum of the largest degrees on each group, minus the homogeneous degree. -/
noncomputable def polynomialUpperExcess (p : MvPolynomial ι R) (r : ℕ) (c : ι → Q) : ℕ :=
  (∑ᶠ g, sSup (polynomialGroupDegrees p c g)) - r

/-- The homogeneous degree minus the sum of the smallest degrees on each group. -/
noncomputable def polynomialLowerExcess (p : MvPolynomial ι R) (r : ℕ) (c : ι → Q) : ℕ :=
  r - ∑ᶠ g, sInf (polynomialGroupDegrees p c g)

/-- The support of the group algebra image. -/
noncomputable def polynomialGradedSupport (p : MvPolynomial ι R) (w : ι → G) : Set G :=
  (polynomialGroupGrade w p).coeff.support

omit [AddCommGroup G] in
private theorem polynomial_excess_eq {p : MvPolynomial ι R} {r : ℕ}
    (hF : HomogeneousMConvex (polynomialExponentSupport p) r) (c : ι → G) :
    let M := convexCopyMatroid hF
    let W : (ι × Fin r) → Set G := fun e => {c e.1}
    upperExcess M W = polynomialUpperExcess p r c ∧
      lowerExcess M W = polynomialLowerExcess p r c := by
  intro M W
  have hfibre (g : G) : fibre W g = Prod.fst ⁻¹' (polynomialWeightGroup c g : Set ι) := by
    ext e
    simp [fibre, W, polynomialWeightGroup, eq_comm]
  have hmax (g : G) : rk M (fibre W g) = sSup (polynomialGroupDegrees p c g) := by
    rw [hfibre]
    exact (convexCopyMatroid_groupCount_greatest hF (polynomialWeightGroup c g)).csSup_eq.symm
  have hmin (g : G) : mandatory M W g = sInf (polynomialGroupDegrees p c g) := by
    have hcompl : {e | ∃ h ∈ W e, h ≠ g} = (fibre W g)ᶜ := by
      ext e
      simp [W, fibre, eq_comm]
    rw [mandatory, hcompl, hfibre, show rank M = r from convexCopyMatroid_rank hF]
    exact (convexCopyMatroid_groupCount_least hF (polynomialWeightGroup c g)).csInf_eq.symm
  have hr : rank M = r := convexCopyMatroid_rank hF
  exact ⟨by rw [upperExcess, mass, polynomialUpperExcess, hr, finsum_congr hmax],
    by rw [lowerExcess, polynomialLowerExcess, hr, finsum_congr hmin]⟩

omit [Fintype ι] in
private theorem polynomial_project_singletons [AddCommGroup Q] {r : ℕ}
    (w : ι → G) (q : G →+ Q) :
    project q (fun e : ι × Fin r => {w e.1}) = fun e => {q (w e.1)} := by
  funext e
  exact Set.image_singleton

private theorem polynomial_projected_excess_eq [AddCommGroup Q] {p : MvPolynomial ι R} {r : ℕ}
    (hF : HomogeneousMConvex (polynomialExponentSupport p) r) (w : ι → G) (q : G →+ Q) :
    let M := convexCopyMatroid hF
    let V := project q (fun e : ι × Fin r => {w e.1})
    upperExcess M V = polynomialUpperExcess p r (q ∘ w) ∧
      lowerExcess M V = polynomialLowerExcess p r (q ∘ w) := by
  simp only [polynomial_project_singletons]
  exact polynomial_excess_eq hF (q ∘ w)

private theorem polynomial_quotientSpread_eq {p : MvPolynomial ι R} {r : ℕ}
    (hF : HomogeneousMConvex (polynomialExponentSupport p) r) (w : ι → G) (H : AddSubgroup G) :
    let c := (QuotientAddGroup.mk' H) ∘ w
    quotientSpread (convexCopyMatroid hF) (fun e => {w e.1}) H =
      max (polynomialUpperExcess p r c) (polynomialLowerExcess p r c) := by
  obtain ⟨hu, hv⟩ := polynomial_projected_excess_eq hF w (QuotientAddGroup.mk' H)
  exact congrArg₂ max hu hv

private theorem polynomial_quotient_le_of_scaled {S : Set G} (hf : S.Finite) (hne : S.Nonempty)
    {n : ℕ} (h : Nat.card (periods S) * n ≤ S.ncard) : n ≤ (periodQuotient S '' S).ncard := by
  let := finite_periods hf hne
  rw [ncard_eq_card_periods_mul] at h
  exact Nat.le_of_mul_le_mul_left h Nat.card_pos

variable [PartialOrder R] [IsOrderedAddMonoid R] {p : MvPolynomial ι R} {r : ℕ}

private theorem polynomial_sums_eq_gradedSupport (hp : ∀ d, 0 ≤ p.coeff d)
    (hF : HomogeneousMConvex (polynomialExponentSupport p) r) (w : ι → G) :
    sums (convexCopyMatroid hF) (fun e => {w e.1}) = polynomialGradedSupport p w :=
  (sums_singletons (convexCopyMatroid hF) (fun e => w e.1)).trans
    (polynomialGroupGrade_support_eq_basisSums hp hF w).symm

private theorem polynomial_gradedSupport_nonempty (hp : ∀ d, 0 ≤ p.coeff d)
    (hF : HomogeneousMConvex (polynomialExponentSupport p) r) (w : ι → G) :
    (polynomialGradedSupport p w).Nonempty := by
  rw [polynomialGradedSupport, polynomialGroupGrade_support_eq_image hp]
  exact hF.nonempty.image _

private theorem polynomial_of_twoSided (hp : ∀ d, 0 ≤ p.coeff d)
    (hF : HomogeneousMConvex (polynomialExponentSupport p) r) (w : ι → G)
    (h : TwoSided (convexCopyMatroid hF) (fun e => {w e.1})) :
    let S := polynomialGradedSupport p w
    let q := periodQuotient S
    1 + max (polynomialUpperExcess p r (q ∘ w)) (polynomialLowerExcess p r (q ∘ w)) ≤
      (q '' S).ncard := by
  intro S q
  let M := convexCopyMatroid hF
  let W : (ι × Fin r) → Set G := fun e => {w e.1}
  let scaled (T : Set G) := Nat.card (periods T) * (1 + quotientSpread M W (periods T)) ≤ T.ncard
  change scaled (sums M W) at h
  rw [polynomial_sums_eq_gradedSupport hp hF w] at h
  simp only [scaled, W, M, polynomial_quotientSpread_eq] at h
  exact polynomial_quotient_le_of_scaled (Finset.finite_toSet _)
    (polynomial_gradedSupport_nonempty hp hF w) h

/-- Truncated two-sided bound on the support in its actual stabilizer quotient. -/
theorem polynomialTwoSided_gap (hp : ∀ d, 0 ≤ p.coeff d)
    (hF : HomogeneousMConvex (polynomialExponentSupport p) r) (w : ι → G) {k : ℕ}
    (ht : NoNTorsion (Nat.factorial (k - 1)) (G ⧸ periods (polynomialGradedSupport p w))) :
    let S := polynomialGradedSupport p w
    let q := periodQuotient S
    1 + min (max (polynomialUpperExcess p r (q ∘ w)) (polynomialLowerExcess p r (q ∘ w)))
        (k * (k + 1)) ≤ (q '' S).ncard := by
  intro S q
  let M := convexCopyMatroid hF
  let W : (ι × Fin r) → Set G := fun e => {w e.1}
  have hS := polynomial_sums_eq_gradedSupport hp hF w
  have h := twoSided_gap (M := M) (W := W) (p := k)
    (fun _ => singleton_nonempty _) (fun _ => finite_singleton _) (by rwa [hS])
  let scaled (T : Set G) :=
    Nat.card (periods T) * (1 + min (quotientSpread M W (periods T)) (k * (k + 1))) ≤ T.ncard
  change scaled (sums M W) at h
  rw [hS] at h
  simp only [scaled, M, W, polynomial_quotientSpread_eq] at h
  exact polynomial_quotient_le_of_scaled (Finset.finite_toSet _)
    (polynomial_gradedSupport_nonempty hp hF w) h

/-- The unconditional truncation at six, obtained with `k = 2`. -/
theorem polynomialTwoSided_gap_six (hp : ∀ d, 0 ≤ p.coeff d)
    (hF : HomogeneousMConvex (polynomialExponentSupport p) r) (w : ι → G) :
    let S := polynomialGradedSupport p w
    let q := periodQuotient S
    1 + min (max (polynomialUpperExcess p r (q ∘ w)) (polynomialLowerExcess p r (q ∘ w))) 6 ≤
      (q '' S).ncard :=
  polynomialTwoSided_gap hp hF w (k := 2) (noOneTorsion _)

/-- Full two-sided bound when one of the group-degree excesses is at most three. -/
theorem polynomialTwoSided_of_small (hp : ∀ d, 0 ≤ p.coeff d)
    (hF : HomogeneousMConvex (polynomialExponentSupport p) r) (w : ι → G)
    (hs : let q := periodQuotient (polynomialGradedSupport p w)
          min (polynomialUpperExcess p r (q ∘ w)) (polynomialLowerExcess p r (q ∘ w)) ≤ 3) :
    let S := polynomialGradedSupport p w
    let q := periodQuotient S
    1 + max (polynomialUpperExcess p r (q ∘ w)) (polynomialLowerExcess p r (q ∘ w)) ≤
      (q '' S).ncard := by
  apply polynomial_of_twoSided hp hF w
  apply twoSided_of_small (fun _ => singleton_nonempty _) (fun _ => finite_singleton _)
  let M := convexCopyMatroid hF
  let W : (ι × Fin r) → Set G := fun e => {w e.1}
  let small (T : Set G) :=
    let V := project (periodQuotient T) W
    min (upperExcess M V) (lowerExcess M V) ≤ 3
  change small (sums M W)
  rw [polynomial_sums_eq_gradedSupport hp hF w]
  obtain ⟨hu, hv⟩ := polynomial_projected_excess_eq hF w
    (periodQuotient (polynomialGradedSupport p w))
  simp only [small, M, W, hu, hv]
  exact hs

/-- Full two-sided bound for weights in a torsion-free additive commutative group. -/
theorem polynomialTwoSided_torsion_free [IsAddTorsionFree G] (hp : ∀ d, 0 ≤ p.coeff d)
    (hF : HomogeneousMConvex (polynomialExponentSupport p) r) (w : ι → G) :
    let S := polynomialGradedSupport p w
    let q := periodQuotient S
    1 + max (polynomialUpperExcess p r (q ∘ w)) (polynomialLowerExcess p r (q ∘ w)) ≤
      (q '' S).ncard := by
  apply polynomial_of_twoSided hp hF w
  apply twoSided_torsion_free (fun _ => singleton_nonempty _) (fun _ => finite_singleton _)
  exact fun _ hn _ hx => (nsmul_eq_zero_iff_right hn.ne').mp hx

end SS3
