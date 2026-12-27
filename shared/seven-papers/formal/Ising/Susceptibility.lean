import Ising.Upper

namespace Ising

open Finset
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {B : Finset V} {η : Config V}

noncomputable def rowSusceptibility (J : Interaction V) (i : V) : ℝ := ∑ j, corr J i j

theorem corr_norm_le_rows (J : Interaction V) (hc : MonotoneBoundaryCoupling J)
    {χ : ℝ} (hχ : 0 ≤ χ) (hrow : ∀ i, rowSusceptibility J i ≤ χ) :
    matrixNorm (correlationMatrix J) ≤ χ := by
  apply norm_le_of_quad (correlationMatrix J) (isHermitian_of_symm _ (corr_symm J)) hχ
  intro a
  rw [abs_of_nonneg (corr_quad_nonneg J a)]
  let c := corr J
  have he₁ : (∑ i, ∑ j, c i j * (a i)^2) = ∑ i, rowSusceptibility J i * (a i)^2 := by
    simp only [rowSusceptibility, c, sum_mul]
  have he₂ : (∑ i, ∑ j, c i j * (a j)^2) = ∑ i, rowSusceptibility J i * (a i)^2 := by
    rw [sum_comm, ← he₁]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    change corr J j i * (a i)^2 = corr J i j * (a i)^2
    rw [corr_symm J j i]
  calc
    quad (correlationMatrix J) a ≤ ∑ i, ∑ j, c i j * ((a i)^2 + (a j)^2) / 2 := by
      simp only [quad, mul_sum, correlationMatrix]
      apply sum_le_sum
      intro i _
      apply sum_le_sum
      intro j _
      calc
        _ = c i j * (a i * a j) := by unfold c; ring
        _ ≤ c i j * (((a i)^2 + (a j)^2) / 2) :=
          mul_le_mul_of_nonneg_left (by nlinarith only [sq_nonneg (a i - a j)]) (corr_nonneg J hc i j)
        _ = _ := by ring
    _ = ∑ i, rowSusceptibility J i * (a i)^2 := by
      simp_rw [div_eq_mul_inv, ← sum_mul, mul_add, sum_add_distrib, he₁, he₂]
      ring
    _ ≤ χ * ∑ i, (a i)^2 := by
      rw [mul_sum]
      exact sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hrow i) (sq_nonneg _)

theorem constant_row_norm [Nonempty V] (J : Interaction V) (hc : MonotoneBoundaryCoupling J)
    {χ : ℝ} (hrow : ∀ i, rowSusceptibility J i = χ) :
    matrixNorm (correlationMatrix J) = χ := by
  have hχ : 0 ≤ χ := by
    rw [← hrow (Classical.choice (inferInstance : Nonempty V))]
    exact sum_nonneg fun i _ ↦ corr_nonneg J hc _ _
  apply le_antisymm (corr_norm_le_rows J hc hχ (fun i ↦ (hrow i).le))
  have hp := quad_le_norm (correlationMatrix J) (fun _ ↦ 1)
  simp only [quad, one_mul, mul_one, one_pow] at hp
  change ∑ i, rowSusceptibility J i ≤ matrixNorm (correlationMatrix J) * ∑ _ : V, (1 : ℝ) at hp
  simp only [hrow, sum_const, nsmul_eq_mul, mul_one] at hp
  have hn : 0 < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos
  exact le_of_mul_le_mul_right
    (by simpa only [card_univ, mul_comm (Fintype.card V : ℝ) χ] using hp) hn

theorem ising_susceptibility_clue (J : Interaction V) (hd : DSS J) (hc : MonotoneBoundaryCoupling J)
    (g : V → ℝ) (q : Law (Finset V)) (f : State B η → ℝ)
    {δ χ : ℝ} (hδ : 0 ≤ δ) (hmax : ∀ x, reveal q x ≤ δ)
    (hχ : 0 ≤ χ) (hrow : ∀ i, rowSusceptibility J i ≤ χ) :
    jointClue (gibbs J g B η) q f ≤ min 1 (δ * χ) :=
  (ising_delta_clue J hd hc g q f hδ hmax).trans
    (min_le_min_left 1 (mul_le_mul_of_nonneg_left (corr_norm_le_rows J hc hχ hrow) hδ))

/-- Positive explained variance with small revealment forces a large norm. -/
theorem norm_lower_of_clue (J : Interaction V) (hd : DSS J) (hc : MonotoneBoundaryCoupling J)
    (g : V → ℝ) (q : Law (Finset V)) (f : State B η → ℝ)
    {δ e : ℝ} (hδ : 0 < δ) (hmax : ∀ x, reveal q x ≤ δ)
    (he : e ≤ jointClue (gibbs J g B η) q f) :
    e / δ ≤ matrixNorm (correlationMatrix J) :=
  (div_le_iff₀ hδ).mpr (by
    simpa only [mul_comm δ] using
      (he.trans ((ising_delta_clue J hd hc g q f hδ.le hmax).trans (min_le_right _ _))))

end Ising
