import Affine.Minors
import Affine.Rearrange

open scoped BigOperators
open Finset Matrix

namespace Affine

set_option linter.unusedSectionVars false

variable {ι ω ν γ : Type*} [Fintype ι] [DecidableEq ι]

abbrev Rest (S : Finset ι) := Cube {i : ι // i ∉ S}

def nativeSplit (S : Finset ι) : Cube ι ≃ Cube S × Rest S :=
  Equiv.piEquivPiSubtypeProd (· ∈ S) (fun _ => Bit)

noncomputable def posterior (S : Finset ι) (f : Cube ι → ℝ) (x : Cube ι) : ℝ :=
  𝔼 w : Rest S, f ((nativeSplit S).symm ((nativeSplit S x).1, w))

noncomputable def revealEval (S : Finset ι) (f : Cube ι → ℝ) (φ : ℝ → ℝ) : ℝ :=
  𝔼 x, φ (posterior S f x)

noncomputable def profileAt [Fintype ω] (E : Cube ι ≃ γ × ω)
    (f : Cube ι → ℝ) (u : γ) : ℝ :=
  𝔼 w, f (E.symm (u, w))

theorem profileAt_congr [Fintype ω] [Fintype ν] (E : Cube ι ≃ γ × ω)
    (D : Cube ι ≃ γ × ν) (h : ∀ x, (E x).1 = (D x).1)
    (f : Cube ι → ℝ) (u : γ) : profileAt E f u = profileAt D f u := by
  have hED (w : ω) : (D (E.symm (u, w))).1 = u := by rw [← h, E.apply_symm_apply]
  have hDE (v : ν) : (E (D.symm (u, v))).1 = u := by rw [h, D.apply_symm_apply]
  let e : ω ≃ ν :=
    { toFun := fun w => (D (E.symm (u, w))).2
      invFun := fun v => (E (D.symm (u, v))).2
      left_inv := fun w => by
        change (E (D.symm (u, (D (E.symm (u, w))).2))).2 = w
        have hp : (u, (D (E.symm (u, w))).2) = D (E.symm (u, w)) :=
          Prod.ext (hED w).symm rfl
        rw [hp, D.symm_apply_apply, E.apply_symm_apply]
      right_inv := fun v => by
        change (D (E.symm (u, (E (D.symm (u, v))).2))).2 = v
        have hp : (u, (E (D.symm (u, v))).2) = E (D.symm (u, v)) :=
          Prod.ext (hDE v).symm rfl
        rw [hp, E.symm_apply_apply, D.apply_symm_apply] }
  apply Fintype.expect_equiv e
  intro w
  change f (E.symm (u, w)) = f (D.symm (u, (D (E.symm (u, w))).2))
  have hp : (u, (D (E.symm (u, w))).2) = D (E.symm (u, w)) :=
    Prod.ext (hED w).symm rfl
  rw [hp, D.symm_apply_apply]

section Ordered
variable [LinearOrder ι] {k : ℕ}

noncomputable def pivotSplit (S : Reveal ι k) : Cube ι ≃ Cube (Fin k) × Rest S.val :=
  (nativeSplit S.val).trans (Equiv.prodCongr
    (Equiv.arrowCongr (Set.powersetCard.orderIsoOfFin S).toEquiv.symm (Equiv.refl _))
    (Equiv.refl _))

theorem pivotSplit_fst (S : Reveal ι k) (x : Cube ι) (i : Fin k) :
    (pivotSplit S x).1 i = x (slot S i) := rfl

theorem pivotSplit_snd (S : Reveal ι k) (x : Cube ι) (i : {j // j ∉ S.val}) :
    (pivotSplit S x).2 i = x i := rfl

theorem pivotSplit_symm_slot (S : Reveal ι k) (u : Cube (Fin k)) (w : Rest S.val)
    (i : Fin k) : (pivotSplit S).symm (u, w) (slot S i) = u i := by
  change (pivotSplit S ((pivotSplit S).symm (u, w))).1 i = u i
  rw [Equiv.apply_symm_apply]

theorem pivotSplit_symm_out (S : Reveal ι k) (u : Cube (Fin k)) (w : Rest S.val)
    {i : ι} (hi : i ∉ S.val) : (pivotSplit S).symm (u, w) i = w ⟨i, hi⟩ := by
  change (pivotSplit S ((pivotSplit S).symm (u, w))).2 ⟨i, hi⟩ = _
  rw [Equiv.apply_symm_apply]

theorem slot_mem (S : Reveal ι k) (i : Fin k) : slot S i ∈ S.val :=
  Finset.orderEmbOfFin_mem S.val S.prop i

theorem exists_slot (S : Reveal ι k) {i : ι} (hi : i ∈ S.val) : ∃ j, slot S j = i := by
  have h := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem S i).mpr hi
  exact h

theorem pivot_flip (S : Reveal ι k) (u : Cube (Fin k)) (w : Rest S.val) (i : Fin k) :
    (pivotSplit S).symm (u + axis i, w) =
      (pivotSplit S).symm (u, w) + axis (slot S i) := by
  funext j
  by_cases hj : j ∈ S.val
  · obtain ⟨l, rfl⟩ := exists_slot S hj
    simp only [Pi.add_apply, pivotSplit_symm_slot]
    by_cases e : l = i
    · subst l; simp
    · have hn : slot S l ≠ slot S i := fun h => e ((slot S).injective h)
      simp [e, hn]
  · have hji : j ≠ slot S i := fun h => hj (h.symm ▸ slot_mem S i)
    simp [pivotSplit_symm_out S _ _ hj, hji]

theorem revealEval_pivot (S : Reveal ι k) (f : Cube ι → ℝ) (φ : ℝ → ℝ) :
    revealEval S.val f φ = 𝔼 u, φ (profileAt (pivotSplit S) f u) := by
  have hp (x : Cube ι) : posterior S.val f x = profileAt (pivotSplit S) f (pivotSplit S x).1 := by
    apply expect_congr rfl
    intro w _
    congr 1
    apply (nativeSplit S.val).injective
    simp [pivotSplit]
    funext i
    change x i = x ((Set.powersetCard.orderIsoOfFin S) ((Set.powersetCard.orderIsoOfFin S).symm i))
    simp
  unfold revealEval
  rw [Fintype.expect_equiv (pivotSplit S) _ (fun uw => φ (profileAt (pivotSplit S) f uw.1))
    (fun x => congrArg φ (hp x))]
  rw [← univ_product_univ, expect_product]
  simp

theorem pivot_symm_add (J : Reveal ι k) (u : Cube (Fin k)) (w : Rest J.val) :
    (pivotSplit J).symm (u, w) = (pivotSplit J).symm (u, 0) + (pivotSplit J).symm (0, w) := by
  funext i
  by_cases hi : i ∈ J.val
  · obtain ⟨j, rfl⟩ := exists_slot J hi
    simp [pivotSplit_symm_slot]
  · simp [pivotSplit_symm_out J _ _ hi]

theorem pivot_vector (J : Reveal ι k) (u : Cube (Fin k)) :
    (pivotSplit J).symm (u, 0) = ∑ i, u i • axis (slot J i) := by
  funext i
  simp only [Finset.sum_apply, Pi.smul_apply]
  by_cases hi : i ∈ J.val
  · obtain ⟨j, rfl⟩ := exists_slot J hi
    rw [pivotSplit_symm_slot, Finset.sum_eq_single j]
    · simp
    · intro l _ h
      exact mul_eq_zero_of_right _ (axis_other (fun e => h ((slot J).injective e).symm))
    · simp
  · rw [pivotSplit_symm_out J u 0 hi]
    simp only [Pi.zero_apply]
    exact (sum_eq_zero (fun j _ =>
      mul_eq_zero_of_right _ (axis_other (i := slot J j) (j := i) (fun e => hi (e.symm ▸ slot_mem J j))))).symm

theorem pivot_affine_row (A : Matrix ι ι Bit) (b : Cube ι)
    (S J : Reveal ι k) (u : Cube (Fin k)) (w : Rest J.val) :
    (pivotSplit S (affine A b ((pivotSplit J).symm (u, w)))).1 =
      minor A S J *ᵥ u + (pivotSplit S (affine A b ((pivotSplit J).symm (0, w)))).1 := by
  funext i
  simp only [pivotSplit_fst, Pi.add_apply]
  rw [pivot_symm_add J u w, affine, mulVec_add]
  simp only [Pi.add_apply]
  rw [add_assoc]
  congr 1
  rw [pivot_vector J u]
  change (A.mulVecLin (∑ j, u j • axis (slot J j))) (slot S i) = _
  rw [map_sum]
  simp only [map_smul, Finset.sum_apply, Pi.smul_apply, Matrix.mulVecLin_apply, mulVec_axis]
  simp [minor, Matrix.mulVec, dotProduct, mul_comm]

def shiftProd (d : ω → Cube (Fin k)) : Cube (Fin k) × ω ≃ Cube (Fin k) × ω where
  toFun p := (p.1 - d p.2, p.2)
  invFun p := (p.1 + d p.2, p.2)
  left_inv p := by simp
  right_inv p := by simp

/-- Binary convex-order comparison for one affine observation with an invertible pivot minor. -/
theorem reveal_comparison (A : Matrix ι ι Bit) (b : Cube ι) (hA : A.det ≠ 0)
    (S J : Reveal ι k) (hp : (minor A S J).det ≠ 0)
    (g : Cube ι → ℝ) (hf : IsIncreasing (g ∘ affine A b))
    (φ : ℝ → ℝ) (hφ : ConvexOn ℝ Set.univ φ) :
    revealEval S.val g φ ≤ revealEval J.val (g ∘ affine A b) φ := by
  let f := g ∘ affine A b
  let F (u : Cube (Fin k)) (w : Rest J.val) := f ((pivotSplit J).symm (u, w))
  let P := minor A S J
  let c (w : Rest J.val) := (pivotSplit S (affine A b ((pivotSplit J).symm (0, w)))).1
  let d (w : Rest J.val) := P⁻¹ *ᵥ (-c w)
  let E := (pivotSplit J).trans (shiftProd d)
  let W := affineEquiv P 0 hp
  let E' := E.trans (Equiv.prodCongr W (Equiv.refl _))
  let D := (affineEquiv A b hA).trans (pivotSplit S)
  have hF (w : Rest J.val) : IsIncreasing (fun u => F u w) := by
    intro u i hu
    change F u w ≤ F (u + axis i) w
    unfold F
    rw [pivot_flip]
    exact hf _ _ (by rwa [pivotSplit_symm_slot])
  have he (x : Cube ι) : (E' x).1 = (D x).1 := by
    let u := (pivotSplit J x).1
    let w := (pivotSplit J x).2
    have hx : (pivotSplit J).symm (u, w) = x := (pivotSplit J).symm_apply_apply x
    have hrow := pivot_affine_row A b S J u w
    rw [hx] at hrow
    change affine P 0 (u - d w) = (pivotSplit S (affine A b x)).1
    rw [hrow]
    change P *ᵥ (u - P⁻¹ *ᵥ (-c w)) + 0 = P *ᵥ u + c w
    rw [add_zero, mulVec_sub, mulVec_inverse_cancel P hp, sub_neg_eq_add]
  have hE (u : Cube (Fin k)) : profileAt E' f (W u) = profile F d u := by
    apply expect_congr rfl
    intro w _
    change f (E.symm (W.symm (W u), w)) = _
    rw [W.symm_apply_apply]
    rfl
  have hD (u : Cube (Fin k)) : profileAt D f u = profileAt (pivotSplit S) g u := by
    apply expect_congr rfl
    intro w _
    change g ((affineEquiv A b hA) ((affineEquiv A b hA).symm ((pivotSplit S).symm (u, w)))) = _
    rw [Equiv.apply_symm_apply]
  have hJ (u : Cube (Fin k)) : profileAt (pivotSplit J) f u = profile F 0 u := by
    unfold profileAt profile
    simp [F]
  rw [revealEval_pivot, revealEval_pivot]
  have hh := profile_rearrange F hF d φ hφ
  simp_rw [← hJ, ← hE, profileAt_congr E' D he, hD] at hh
  rw [Fintype.expect_equiv W _ (fun u => φ (profileAt (pivotSplit S) g u)) (fun _ => rfl)] at hh
  exact hh

/-- The same matching is used across the entire fixed reveal size. -/
theorem averaged_reveal_comparison (A : Matrix ι ι Bit) (b : Cube ι) (hA : A.det ≠ 0)
    (g : Cube ι → ℝ) (hf : IsIncreasing (g ∘ affine A b))
    (φ : ℝ → ℝ) (hφ : ConvexOn ℝ Set.univ φ) (k : ℕ) :
    (𝔼 S : Reveal ι k, revealEval S.val g φ) ≤
      𝔼 J : Reveal ι k, revealEval J.val (g ∘ affine A b) φ := by
  obtain ⟨e, he⟩ := reveal_matching A hA k
  rw [← Fintype.expect_equiv e _ (fun J => revealEval J.val (g ∘ affine A b) φ) (fun _ => rfl)]
  exact expect_le_expect (fun S _ => reveal_comparison A b hA S (e S) (he S) g hf φ hφ)

#print axioms averaged_reveal_comparison

end Ordered
end Affine

