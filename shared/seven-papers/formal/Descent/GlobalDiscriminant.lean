import Descent.GlobalFields
import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.Analysis.Real.Pi.Bounds

namespace Seven.Descent.Global

open NumberField NumberField.InfinitePlace
noncomputable section

def orderFamily (a : Side) : Fin 4 → O a := ![1, s a, z a, s a * z a]

def gram : Side → Matrix (Fin 4) (Fin 4) ℤ
  | .J => !![4,0,2,0; 0,12,0,6; 2,0,10,12; 0,6,12,30]
  | .B => !![4,0,2,0; 0,12,0,6; 2,0,-10,24; 0,6,24,-30]

theorem gram_eq (a : Side) : Algebra.traceMatrix ℤ (orderFamily a) = gram a := by
  ext i j
  rw [Algebra.traceMatrix_apply,Algebra.traceForm_apply]
  apply Int.cast_injective (α := ℚ)
  rw [trace]
  cases a <;> fin_cases i <;> fin_cases j <;> decide +kernel

def disc : Side → ℤ
  | .J => 4752
  | .B => -10224

set_option maxRecDepth 4096 in
theorem order_discr (a : Side) : Algebra.discr ℤ (orderFamily a) = disc a := by
  rw [Algebra.discr_def,gram_eq,Matrix.det_succ_row_zero,Fin.sum_univ_four]
  simp only [Matrix.det_fin_three]
  cases a <;> decide +kernel

theorem index_square (a : Side) : ∃ n : ℤ, disc a = n^2 * discr (K a) := by
  classical
  let e : Module.Free.ChooseBasisIndex ℤ (O a) ≃ Fin 4 :=
    Fintype.equivFinOfCardEq (by rw [← Module.finrank_eq_card_basis (integralBasis (K a)),degree])
  let b := (RingOfIntegers.basis (K a)).reindex e
  refine ⟨(b.toMatrix (orderFamily a)).det,?_⟩
  rw [← order_discr,← discr_eq_discr _ b,← Algebra.discr_of_matrix_vecMul,b.toMatrix_map_vecMul]

theorem signature_sum (a : Side) :
    nrRealPlaces (K a) + 2 * nrComplexPlaces (K a) = 4 :=
  (card_add_two_mul_card_eq_rank _).trans (degree a)

theorem complex_B : nrComplexPlaces (K .B) = 1 := by
  obtain ⟨n,hn⟩ := index_square .B
  change -10224 = _ at hn
  have h : discr (K .B) < 0 := by
    by_contra! h
    have := mul_nonneg (sq_nonneg n) h
    omega
  have hs := sign_discr (K .B)
  rw [Int.sign_eq_neg_one_of_neg h] at hs
  have hsum := signature_sum .B
  have hle : nrComplexPlaces (K .B) ≤ 2 := by omega
  interval_cases nrComplexPlaces (K .B) <;> norm_num at *

theorem disc_bound (a : Side) : |(discr (K a) : ℝ)| ≤ |(disc a : ℝ)| := by
  obtain ⟨n,hn⟩ := index_square a
  have hne : n ≠ 0 := by
    intro h
    rw [h] at hn
    cases a <;> norm_num [disc] at hn
  have hm : (1:ℤ) ≤ n^2 := by have := sq_pos_of_ne_zero hne; omega
  have ha : |discr (K a)| ≤ |disc a| := by
    rw [hn,abs_mul,abs_of_nonneg (sq_nonneg n)]
    exact le_mul_of_one_le_left (abs_nonneg _) hm
  exact_mod_cast ha

theorem bound_J : minkowskiNormBound (K .J) < 11 := by
  have hsum := signature_sum .J
  have hp : 4 / Real.pi ≤ (13/10 : ℝ) := by
    rw [div_le_iff₀ Real.pi_pos]
    linarith [Real.pi_gt_d2]
  have hs : Real.sqrt |(discr (K .J) : ℝ)| ≤ 69 := by
    apply Real.sqrt_le_iff.mpr
    have h := disc_bound .J
    norm_num [disc] at h
    exact ⟨by norm_num,by linarith⟩
  rw [minkowskiNormBound,degree]
  have hle : nrComplexPlaces (K .J) ≤ 2 := by omega
  have hpow : (4 / Real.pi) ^ nrComplexPlaces (K .J) ≤ (13/10 : ℝ)^2 :=
    (pow_le_pow_left₀ (by positivity) hp _).trans (pow_le_pow_right₀ (by norm_num) hle)
  apply lt_of_le_of_lt (mul_le_mul hpow (mul_le_mul_of_nonneg_left hs (by positivity))
    (by positivity) (by positivity))
  norm_num [Nat.factorial]

theorem bound_B : minkowskiNormBound (K .B) < 13 := by
  have hp : 4 / Real.pi ≤ (13/10 : ℝ) := by
    rw [div_le_iff₀ Real.pi_pos]
    linarith [Real.pi_gt_d2]
  have hs : Real.sqrt |(discr (K .B) : ℝ)| ≤ 102 := by
    apply Real.sqrt_le_iff.mpr
    have h := disc_bound .B
    norm_num [disc] at h
    exact ⟨by norm_num,by linarith⟩
  rw [minkowskiNormBound,degree,complex_B,pow_one]
  apply lt_of_le_of_lt (mul_le_mul hp (mul_le_mul_of_nonneg_left hs (by positivity))
    (by positivity) (by positivity))
  norm_num [Nat.factorial]

end
end Seven.Descent.Global
