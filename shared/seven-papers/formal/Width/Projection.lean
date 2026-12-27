import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped BigOperators Matrix

namespace Width

variable {I J D : Type*} [Fintype D]

theorem dot_self_nonneg (x : D → ℝ) : 0 ≤ x ⬝ᵥ x :=
  Finset.sum_nonneg fun _ _ => mul_self_nonneg _

noncomputable def projection [Fintype I] (h : D → ℝ) (v : I → D → ℝ) : D → ℝ :=
  ∑ i, (h ⬝ᵥ v i) • v i

theorem dot_projection [Fintype I] (h : D → ℝ) (v : I → D → ℝ) :
    h ⬝ᵥ projection h v = ∑ i, (h ⬝ᵥ v i)^2 := by
  simp [projection, dotProduct_sum, dotProduct_smul, smul_eq_mul, pow_two]

theorem projection_dot_basis [Fintype I] (h : D → ℝ) (v : I → D → ℝ)
    (hv : ∀ i, v i ⬝ᵥ v i = 1)
    (ho : ∀ i j, i ≠ j → v i ⬝ᵥ v j = 0) (j : I) :
    projection h v ⬝ᵥ v j = h ⬝ᵥ v j := by
  classical
  rw [projection, sum_dotProduct]
  rw [Finset.sum_eq_single j]
  · simp [smul_dotProduct, hv j]
  · intro i _ hij
    simp [smul_dotProduct, ho i j hij]
  · simp

theorem projection_dot_self [Fintype I] (h : D → ℝ) (v : I → D → ℝ)
    (hv : ∀ i, v i ⬝ᵥ v i = 1)
    (ho : ∀ i j, i ≠ j → v i ⬝ᵥ v j = 0) :
    projection h v ⬝ᵥ projection h v = ∑ i, (h ⬝ᵥ v i)^2 := by
  conv_lhs => rhs; rw [projection]
  simp [dotProduct_sum, dotProduct_smul, projection_dot_basis h v hv ho, smul_eq_mul, pow_two]

theorem projections_orthogonal [Fintype I] [Fintype J]
    (h : D → ℝ) (v : I → D → ℝ) (w : J → D → ℝ)
    (ho : ∀ i j, v i ⬝ᵥ w j = 0) : projection h v ⬝ᵥ projection h w = 0 := by
  simp [projection, sum_dotProduct, dotProduct_sum, dotProduct_smul, smul_dotProduct, ho]

theorem bessel [Fintype I] (h : D → ℝ) (v : I → D → ℝ)
    (hv : ∀ i, v i ⬝ᵥ v i = 1)
    (ho : ∀ i j, i ≠ j → v i ⬝ᵥ v j = 0) :
    ∑ i, (h ⬝ᵥ v i)^2 ≤ h ⬝ᵥ h := by
  have hp := dot_self_nonneg (h - projection h v)
  rw [sub_dotProduct, dotProduct_sub, dotProduct_sub,
    dotProduct_comm (projection h v) h, dot_projection, projection_dot_self h v hv ho] at hp
  linarith

/-- Dot product factorization for two tensor factors, in coordinates. -/
theorem dot_tensor {D' : Type*} [Fintype D'] (x y : D → ℝ) (u v : D' → ℝ) :
    (fun i : D × D' => x i.1 * u i.2) ⬝ᵥ (fun i => y i.1 * v i.2) =
    (x ⬝ᵥ y) * (u ⬝ᵥ v) := by
  simp only [dotProduct, Fintype.sum_prod_type, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Dot product factorization for an arbitrary block of letters. -/
theorem dot_tensor_word [Fintype I] [DecidableEq I] (x y : I → D → ℝ) :
    (fun d : I → D => ∏ i, x i (d i)) ⬝ᵥ (fun d => ∏ i, y i (d i)) =
      ∏ i, (x i ⬝ᵥ y i) := by
  simp only [dotProduct, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun i (d : D) => x i d * y i d)).symm

end Width


