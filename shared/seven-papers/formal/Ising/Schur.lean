import Ising.Upper

namespace Ising

open Finset
open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma pair_le_weighted (a b u v : ℝ) (hu : 0 < u) (hv : 0 < v) :
    a*b ≤ ((v/u)*a^2 + (u/v)*b^2)/2 := by
  apply (mul_le_mul_iff_left₀ (mul_pos hu hv)).mp
  have he : (((v/u)*a^2 + (u/v)*b^2)/2)*(u*v) = ((a*v)^2+(b*u)^2)/2 := by
    field_simp
  rw [he]
  nlinarith only [sq_nonneg (a*v-b*u)]

theorem weighted_rows_quad (M : Matrix ι ι ℝ) (hM : ∀ i j, M i j = M j i)
    (hMn : ∀ i j, 0 ≤ M i j) (w : ι → ℝ) (hw : ∀ i, 0 < w i) {C : ℝ}
    (hrow : ∀ i, ∑ j, M i j * (w j / w i) ≤ C) (a : ι → ℝ) :
    quad M a ≤ C * ∑ i, (a i)^2 := by
  let T i j := M i j * (w j / w i) * (a i)^2
  have ht : (∑ i, ∑ j, T i j) = ∑ i, (∑ j, M i j * (w j / w i)) * (a i)^2 := by
    simp only [T, sum_mul]
  have ht' : (∑ i, ∑ j, T j i) = ∑ i, ∑ j, T i j := sum_comm
  calc
    quad M a ≤ ∑ i, ∑ j, (T i j + T j i)/2 := by
      simp only [quad, mul_sum]
      apply sum_le_sum
      intro i _
      apply sum_le_sum
      intro j _
      have he : (T i j + T j i)/2 =
          M i j * (((w j/w i)*(a i)^2 + (w i/w j)*(a j)^2)/2) := by
        unfold T
        rw [hM j i]
        ring
      rw [he]
      calc
        _ = M i j * (a i*a j) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (pair_le_weighted _ _ _ _ (hw i) (hw j)) (hMn i j)
    _ = ∑ i, ∑ j, T i j := by
      simp_rw [div_eq_mul_inv, ← sum_mul, sum_add_distrib, ht']
      ring
    _ ≤ _ := by
      rw [ht, mul_sum]
      exact sum_le_sum (fun i _ ↦ mul_le_mul_of_nonneg_right (hrow i) (sq_nonneg _))

theorem corr_norm_le_weighted_rows {V : Type*} [Fintype V] [DecidableEq V]
    (J : Interaction V) (hc : MonotoneBoundaryCoupling J) (w : V → ℝ)
    (hw : ∀ i, 0 < w i) {C : ℝ} (hC : 0 ≤ C)
    (hrow : ∀ i, ∑ j, corr J i j * (w j / w i) ≤ C) :
    matrixNorm (correlationMatrix J) ≤ C := by
  apply norm_le_of_quad (correlationMatrix J) (isHermitian_of_symm _ (corr_symm J)) hC
  intro a
  rw [abs_of_nonneg (corr_quad_nonneg J a)]
  exact weighted_rows_quad (correlationMatrix J) (corr_symm J) (corr_nonneg J hc) w hw hrow a

end Ising
