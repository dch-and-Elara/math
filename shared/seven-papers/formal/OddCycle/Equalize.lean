import Width.BlockTheta
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Ring

open scoped Matrix

namespace Width

/-- Shrink each old unit vector to the desired handle overlap and use one
private coordinate per letter to restore unit length. -/
noncomputable def AlphabetRepresentation.equalize {A H : Type*} [Fintype A] [Fintype H]
    {r : A → A → Prop} {τ : ℝ} (hτ : 0 < τ)
    (v : A → H → ℝ) (h : H → ℝ)
    (hunit : ∀ a, v a ⬝ᵥ v a = 1) (hh : h ⬝ᵥ h = 1)
    (horth : ∀ a b, ¬ r a b → v a ⬝ᵥ v b = 0)
    (hoverlap : ∀ a, τ⁻¹ ≤ (h ⬝ᵥ v a)^2) :
    AlphabetRepresentation (H := H ⊕ A) r τ := by
  classical
  let overlapSq (a : A) : ℝ := (h ⬝ᵥ v a)^2
  let scale (a : A) : ℝ := Real.sqrt (τ⁻¹ / overlapSq a)
  let fill (a : A) : ℝ := Real.sqrt (1 - (scale a)^2)
  have hpos (a : A) : 0 < overlapSq a := (inv_pos.mpr hτ).trans_le (hoverlap a)
  have hscale (a : A) : (scale a)^2 = τ⁻¹ / overlapSq a :=
    Real.sq_sqrt (div_nonneg (inv_pos.mpr hτ).le (hpos a).le)
  have hfill (a : A) : (fill a)^2 = 1 - (scale a)^2 := by
    apply Real.sq_sqrt
    apply sub_nonneg.mpr
    rw [hscale]
    exact (div_le_one (hpos a)).mpr (hoverlap a)
  let w (a : A) : H ⊕ A → ℝ :=
    Sum.elim (scale a • v a) (Pi.single a (fill a) : A → ℝ)
  let handle : H ⊕ A → ℝ := Sum.elim h (0 : A → ℝ)
  refine ⟨w, handle, ?_, ?_, ?_, ?_⟩
  · intro a
    have he : w a ⬝ᵥ w a = (scale a)^2 + (fill a)^2 := by
      simp [w, sumElim_dotProduct_sumElim, smul_dotProduct, dotProduct_smul,
        hunit, smul_eq_mul, pow_two]
    rw [he, hfill]
    ring
  · simp [handle, sumElim_dotProduct_sumElim, hh]
  · intro a b hab
    have hne : a ≠ b := by
      intro he
      subst b
      have hz := horth a a hab
      rw [hunit] at hz
      exact one_ne_zero hz
    simp [w, sumElim_dotProduct_sumElim, smul_dotProduct, dotProduct_smul,
      horth a b hab, Pi.single_eq_of_ne hne.symm]
  · intro a
    have he : (scale a)^2 * overlapSq a = τ⁻¹ := by
      rw [hscale, div_mul_cancel₀ _ (hpos a).ne']
    simpa [handle, w, sumElim_dotProduct_sumElim, dotProduct_smul,
      smul_eq_mul, mul_pow, overlapSq] using he

#print axioms Width.AlphabetRepresentation.equalize

end Width
