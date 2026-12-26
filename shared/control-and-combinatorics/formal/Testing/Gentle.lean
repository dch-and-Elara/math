import Testing.MatrixTrace
import Mathlib.Tactic.NoncommRing

namespace Journal.Testing

open Matrix Journal.Shorting Journal.KernelBound
open scoped BigOperators MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem effect_square_le_one {F : Mat n} (hF : IsEffect F) : F * F ≼ 1 := by
  have h₀ : (0 : Mat n) ≤ F := hF.1.nonneg
  have h₁ : F ≤ 1 := Matrix.le_iff.mpr hF.2
  have hnorm := (CStarAlgebra.norm_le_one_iff_of_nonneg F h₀).mpr h₁
  exact Matrix.le_iff.mp ((CStarAlgebra.mul_self_le_of_nonneg_of_norm_le_one h₀ hnorm).trans h₁)

private theorem gram_right_le {F X : Mat n} (hF : F.IsHermitian) (hF₁ : F * F ≼ 1) :
    ((X * F)ᴴ * (X * F)).trace.re ≤ (Xᴴ * X).trace.re := by
  have h : ((X * F)ᴴ * (X * F)).trace.re = tracePair (Xᴴ * X) (F * F) := by
    rw [Matrix.conjTranspose_mul, hF.eq]
    have hid : F * Xᴴ * (X * F) = (F * (Xᴴ * X)) * F := by noncomm_ring
    rw [hid, Matrix.trace_mul_cycle]
    unfold tracePair
    rw [Matrix.trace_mul_comm]
  rw [h]
  simpa only [tracePair, mul_one] using
    tracePair_mono_right (Matrix.posSemidef_conjTranspose_mul_self X) hF₁

private theorem compressed_gram_trace {A P : Mat n} (hA : A.PosSemidef)
    (hP : P.IsHermitian) (hPP : P * P = P) :
    ((CFC.sqrt A * P)ᴴ * (CFC.sqrt A * P)).trace.re = tracePair A P := by
  rw [Matrix.conjTranspose_mul, hP.eq, (sqrt_isHermitian A).eq]
  have h : P * CFC.sqrt A * (CFC.sqrt A * P) = P * (CFC.sqrt A * CFC.sqrt A) * P := by
    noncomm_ring
  rw [h, sqrt_mul_self hA, Matrix.trace_mul_cycle, hPP, tracePair, Matrix.trace_mul_comm]

/-- A Hermitian contraction detects at most the gentle-measurement bound.
This uniform estimate applies to the spectral sign as well as to POVM effects. -/
theorem gentle_contraction {A P F : Mat n} (hA : A.PosSemidef)
    (hP : P.IsHermitian) (hPP : P * P = P)
    (hF : F.IsHermitian) (hF₁ : F * F ≼ 1) :
    |tracePair (A - compress P A) F| ≤
      2 * Real.sqrt A.trace.re * Real.sqrt (tracePair A (1 - P)) := by
  let S := CFC.sqrt A
  let X := S * (1 - P)
  let Y := S * P
  have hS : Sᴴ = S := (sqrt_isHermitian A).eq
  have hSS : S * S = A := sqrt_mul_self hA
  have hQ : (1 - P) * (1 - P) = 1 - P := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, one_mul, one_mul, mul_one, hPP,
      sub_self, sub_zero]
  have hX : (Xᴴ * X).trace.re = tracePair A (1 - P) :=
    compressed_gram_trace hA (isHermitian_one.sub hP) hQ
  have hY : (Yᴴ * Y).trace.re ≤ A.trace.re := by
    rw [compressed_gram_trace hA hP hPP]
    exact tracePair_effect_le_trace hA (projection_effect hP hPP)
  have hS₀ : (Sᴴ * S).trace.re = A.trace.re := by rw [hS, hSS]
  have hid : (A - compress P A) * F = Xᴴ * (S * F) + Yᴴ * (X * F) := by
    simp only [X, Y, Matrix.conjTranspose_mul, (isHermitian_one.sub hP).eq, hP.eq, hS,
      compress, ← hSS]
    noncomm_ring
  have htr : tracePair (A - compress P A) F = tracePair Xᴴ (S * F) + tracePair Yᴴ (X * F) := by
    simp only [tracePair, hid, Matrix.trace_add, Complex.add_re]
  have h1 := abs_tracePair_adjoint_le X (S * F)
  have h2 := abs_tracePair_adjoint_le Y (X * F)
  rw [hX] at h1
  calc
    _ ≤ |tracePair Xᴴ (S * F)| + |tracePair Yᴴ (X * F)| := by rw [htr]; exact abs_add_le _ _
    _ ≤ Real.sqrt (tracePair A (1 - P)) * Real.sqrt A.trace.re +
        Real.sqrt A.trace.re * Real.sqrt (tracePair A (1 - P)) := by
      apply add_le_add
      · exact h1.trans (mul_le_mul_of_nonneg_left
          (Real.sqrt_le_sqrt ((gram_right_le hF hF₁).trans_eq hS₀)) (Real.sqrt_nonneg _))
      · refine h2.trans (mul_le_mul (Real.sqrt_le_sqrt hY) ?_ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
        exact Real.sqrt_le_sqrt ((gram_right_le hF hF₁).trans_eq hX)
    _ = _ := by ring

/-- The form of gentle measurement needed to change the state in a test. -/
theorem gentle_effect {A P F : Mat n} (hA : A.PosSemidef)
    (hP : P.IsHermitian) (hPP : P * P = P) (hF : IsEffect F) :
    |tracePair A F - tracePair (compress P A) F| ≤
      2 * Real.sqrt A.trace.re * Real.sqrt (tracePair A (1 - P)) := by
  rw [← tracePair_sub_left]
  exact gentle_contraction hA hP hPP hF.1.isHermitian (effect_square_le_one hF)

/-- With a bin probability cutoff, total unweighted complement leakage is
bounded by the observable probability-weighted leakage divided by the cutoff. -/
theorem leakage_sum_le_of_cutoff {I : Type*} [Fintype I] (B P : I → Mat n) (p : I → ℝ)
    {p₀ : ℝ} (hp₀ : 0 < p₀) (hp : ∀ i, p₀ ≤ p i)
    (hB : ∀ i, (B i).PosSemidef) (hP : ∀ i, (P i).IsHermitian) (hPP : ∀ i, P i * P i = P i) :
    (∑ i, (leakage (P i) (B i)).trace.re) ≤ (∑ i, p i * tracePair (B i) (1 - P i)) / p₀ := by
  apply (le_div_iff₀ hp₀).mpr
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => by
    rw [trace_leakage (hPP i), mul_comm _ p₀]
    exact mul_le_mul_of_nonneg_right (hp i)
      (tracePair_nonneg (hB i) (projection_effect (hP i) (hPP i)).2)

/-- The sum of per-cell gentle bounds is controlled by total mass times
total observed projection leakage. -/
theorem gentle_sum_effect {I : Type*} [Fintype I] (A P F : I → Mat n)
    (hA : ∀ i, (A i).PosSemidef) (hP : ∀ i, (P i).IsHermitian)
    (hPP : ∀ i, P i * P i = P i) (hF : ∀ i, IsEffect (F i)) :
    (∑ i, |tracePair (A i) (F i) - tracePair (compress (P i) (A i)) (F i)|) ≤
      2 * Real.sqrt (∑ i, (A i).trace.re) * Real.sqrt (∑ i, tracePair (A i) (1 - P i)) := by
  have h := Real.sum_sqrt_mul_sqrt_le Finset.univ
    (fun i => (Complex.nonneg_iff.mp (hA i).trace_nonneg).1)
    (fun i => tracePair_nonneg (hA i) (projection_effect (hP i) (hPP i)).2)
  calc
    _ ≤ ∑ i, 2 * Real.sqrt (A i).trace.re * Real.sqrt (tracePair (A i) (1 - P i)) :=
      Finset.sum_le_sum fun i _ => gentle_effect (hA i) (hP i) (hPP i) (hF i)
    _ = 2 * ∑ i, Real.sqrt (A i).trace.re * Real.sqrt (tracePair (A i) (1 - P i)) := by
      simp only [Finset.mul_sum, mul_assoc]
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left h (by norm_num)

#print axioms gentle_contraction
#print axioms leakage_sum_le_of_cutoff

end Journal.Testing
