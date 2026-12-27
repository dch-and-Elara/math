import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith

open scoped BigOperators

namespace Width

noncomputable def normalizedFactor (τ : ℝ) (len : ℕ → ℕ) (w : ℕ → ℝ) (j : ℕ) : ℝ :=
  w (j+1) / (τ ^ len j * w j)

theorem compressed_total_loss (τ : ℝ) (len : ℕ → ℕ) (w : ℕ → ℝ) (k : ℕ)
    (hτ : 0 < τ) (hw : ∀ j, 0 < w j) :
    ∑ j ∈ Finset.range k, -Real.log (normalizedFactor τ len w j) =
      (∑ j ∈ Finset.range k, len j : ℕ) * Real.log τ + Real.log (w 0) - Real.log (w k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih, Nat.cast_add, normalizedFactor,
      Real.log_div (hw _).ne' (mul_pos (pow_pos hτ _) (hw _)).ne',
      Real.log_mul (pow_pos hτ _).ne' (hw _).ne', Real.log_pow]
    ring

theorem compressed_residual_loss (τ : ℝ) (len : ℕ → ℕ) (w : ℕ → ℝ)
    (k : ℕ) (hτ : 0 < τ) (hw : ∀ j, 0 < w j) :
    ∑ j ∈ Finset.range k, (1 - normalizedFactor τ len w j) ≤
      (∑ j ∈ Finset.range k, len j : ℕ) * Real.log τ + Real.log (w 0) - Real.log (w k) := by
  rw [← compressed_total_loss τ len w k hτ hw]
  apply Finset.sum_le_sum
  intro j _
  have hb : 0 < normalizedFactor τ len w j :=
    div_pos (hw _) (mul_pos (pow_pos hτ _) (hw _))
  linarith [Real.log_le_sub_one_of_pos hb]

end Width
