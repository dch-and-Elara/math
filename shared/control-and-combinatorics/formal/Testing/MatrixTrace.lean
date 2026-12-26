import Shorting.Reference
import KernelBound.PositiveMatrices

namespace Journal.Testing

open Matrix Journal.Shorting Journal.KernelBound
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A binary POVM effect. -/
def IsEffect (F : Mat n) : Prop := F.PosSemidef ∧ (1 - F).PosSemidef

omit [Fintype n] in
theorem effect_complement {F : Mat n} (hF : IsEffect F) : IsEffect (1 - F) :=
  ⟨hF.2, by simpa only [sub_sub_cancel] using hF.1⟩

omit [DecidableEq n] in
theorem tracePair_add_left (A B C : Mat n) :
    tracePair (A + B) C = tracePair A C + tracePair B C := by
  simp only [tracePair, Matrix.add_mul, Matrix.trace_add, Complex.add_re]

omit [DecidableEq n] in
theorem tracePair_sub_left (A B C : Mat n) :
    tracePair (A - B) C = tracePair A C - tracePair B C := by
  simp only [tracePair, Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re]

omit [DecidableEq n] in
theorem tracePair_add_right (A B C : Mat n) :
    tracePair A (B + C) = tracePair A B + tracePair A C := by
  simp only [tracePair, Matrix.mul_add, Matrix.trace_add, Complex.add_re]

omit [DecidableEq n] in
theorem tracePair_sub_right (A B C : Mat n) :
    tracePair A (B - C) = tracePair A B - tracePair A C := by
  simp only [tracePair, Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]

theorem tracePair_mono_left {A B F : Mat n} (h : A ≼ B) (hF : F.PosSemidef) :
    tracePair A F ≤ tracePair B F := by
  have hz := tracePair_nonneg h hF
  rwa [tracePair_sub_left, sub_nonneg] at hz

theorem tracePair_mono_right {A F G : Mat n} (hA : A.PosSemidef) (h : F ≼ G) :
    tracePair A F ≤ tracePair A G := by
  have hz := tracePair_nonneg hA h
  rwa [tracePair_sub_right, sub_nonneg] at hz

theorem tracePair_effect_le_trace {A F : Mat n} (hA : A.PosSemidef) (hF : IsEffect F) :
    tracePair A F ≤ A.trace.re := by
  simpa only [tracePair, mul_one] using tracePair_mono_right hA (show F ≼ 1 from hF.2)

omit [DecidableEq n] in
theorem projection_posSemidef {P : Mat n} (hP : P.IsHermitian) (hPP : P * P = P) :
    P.PosSemidef := by
  simpa only [hP.eq, hPP] using Matrix.posSemidef_conjTranspose_mul_self P

theorem projection_effect {P : Mat n} (hP : P.IsHermitian) (hPP : P * P = P) :
    IsEffect P := by
  refine ⟨projection_posSemidef hP hPP, projection_posSemidef (isHermitian_one.sub hP) ?_⟩
  rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, one_mul, one_mul, mul_one, hPP, sub_self,
    sub_zero]

theorem trace_leakage {P A : Mat n} (hPP : P * P = P) :
    (leakage P A).trace.re = tracePair A (1 - P) := by
  have hQ : (1 - P) * (1 - P) = 1 - P := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, one_mul, one_mul, mul_one, hPP,
      sub_self, sub_zero]
  rw [leakage, compress, Matrix.trace_mul_cycle, hQ, tracePair, Matrix.trace_mul_comm]

section Frobenius

open scoped Matrix.Norms.Frobenius

private theorem sqrt_gram_trace (X : Mat n) : Real.sqrt ((Xᴴ * X).trace.re) = ‖X‖ := by
  have h := congrArg Complex.re (Matrix.frobenius_norm_sq_eq_trace X)
  rw [Matrix.trace_mul_comm X] at h
  change (((‖X‖ : ℝ) : ℂ) ^ 2).re = (Xᴴ * X).trace.re at h
  rw [← Complex.ofReal_pow, Complex.ofReal_re] at h
  rw [← h, Real.sqrt_sq (norm_nonneg _)]

/-- The Hilbert--Schmidt Cauchy--Schwarz estimate in a form valid for arbitrary
complex matrices. -/
theorem abs_tracePair_adjoint_le (X Y : Mat n) :
    |tracePair Xᴴ Y| ≤ Real.sqrt ((Xᴴ * X).trace.re) * Real.sqrt ((Yᴴ * Y).trace.re) := by
  rw [sqrt_gram_trace, sqrt_gram_trace, ← Matrix.frobenius_norm_conjTranspose X]
  exact (Complex.abs_re_le_norm _).trans (Matrix.norm_trace_mul_le_frobenius_norm Xᴴ Y)

end Frobenius

theorem sqrt_isHermitian (A : Mat n) : (CFC.sqrt A).IsHermitian :=
  (CFC.sqrt_nonneg A).posSemidef.isHermitian

theorem sqrt_mul_self {A : Mat n} (hA : A.PosSemidef) : CFC.sqrt A * CFC.sqrt A = A :=
  CFC.sqrt_mul_sqrt_self A hA.nonneg

/-- Inserting a positive operator between square roots gives a bound by the
geometric mean of the two corresponding outcome weights. -/
theorem tracePair_sqrt_insert_le {A B F : Mat n}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (hF : F.PosSemidef) :
    |tracePair (CFC.sqrt A) (F * CFC.sqrt B)| ≤
      Real.sqrt (tracePair A F) * Real.sqrt (tracePair B F) := by
  let S := CFC.sqrt F
  have hS : Sᴴ = S := (sqrt_isHermitian F).eq
  have hSS : S * S = F := sqrt_mul_self hF
  have hgram (R : Mat n) (hR : R.PosSemidef) :
      (((S * CFC.sqrt R)ᴴ * (S * CFC.sqrt R)).trace).re = tracePair R F := by
    rw [Matrix.conjTranspose_mul, hS, (sqrt_isHermitian R).eq]
    rw [show CFC.sqrt R * S * (S * CFC.sqrt R) =
        CFC.sqrt R * F * CFC.sqrt R by
      simp only [mul_assoc, ← hSS]]
    rw [Matrix.trace_mul_cycle, sqrt_mul_self hR]
    rfl
  have h := abs_tracePair_adjoint_le (S * CFC.sqrt A) (S * CFC.sqrt B)
  rw [hgram A hA, hgram B hB] at h
  rw [Matrix.conjTranspose_mul, hS, (sqrt_isHermitian A).eq] at h
  simpa only [tracePair, mul_assoc, ← hSS] using h

/-- Quantitative overlap from a binary test, with the two error probabilities
kept separate. -/
theorem overlap_le_test {A B F : Mat n} (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hF : IsEffect F) :
    tracePair (CFC.sqrt A) (CFC.sqrt B) ≤
      Real.sqrt A.trace.re * Real.sqrt (tracePair B F) +
      Real.sqrt (tracePair A (1 - F)) * Real.sqrt B.trace.re := by
  have hsplit : CFC.sqrt B = F * CFC.sqrt B + (1 - F) * CFC.sqrt B := by
    rw [← Matrix.add_mul, add_comm F, sub_add_cancel, one_mul]
  calc
    _ = tracePair (CFC.sqrt A) (F * CFC.sqrt B) +
        tracePair (CFC.sqrt A) ((1 - F) * CFC.sqrt B) := by
      rw [← tracePair_add_right, ← hsplit]
    _ ≤ Real.sqrt (tracePair A F) * Real.sqrt (tracePair B F) +
        Real.sqrt (tracePair A (1 - F)) * Real.sqrt (tracePair B (1 - F)) :=
      add_le_add ((le_abs_self _).trans (tracePair_sqrt_insert_le hA hB hF.1))
        ((le_abs_self _).trans (tracePair_sqrt_insert_le hA hB hF.2))
    _ ≤ _ := add_le_add
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (tracePair_effect_le_trace hA hF))
        (Real.sqrt_nonneg _))
      (mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (tracePair_effect_le_trace hB (effect_complement hF)))
        (Real.sqrt_nonneg _))

/-- In particular, a common trace cap and a bound on total test error give the
dimension-free square-root estimate. -/
theorem overlap_le_of_total_error {A B F : Mat n} (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hF : IsEffect F) {M ε : ℝ} (hMA : A.trace.re ≤ M) (hMB : B.trace.re ≤ M)
    (he : tracePair A (1 - F) + tracePair B F ≤ ε) :
    tracePair (CFC.sqrt A) (CFC.sqrt B) ≤ 2 * Real.sqrt M * Real.sqrt ε := by
  have ha : tracePair A (1 - F) ≤ ε := le_trans
    (le_add_of_nonneg_right (tracePair_nonneg hB hF.1)) he
  have hb : tracePair B F ≤ ε := le_trans
    (le_add_of_nonneg_left (tracePair_nonneg hA hF.2)) he
  refine (overlap_le_test hA hB hF).trans ?_
  have h₁ := mul_le_mul (Real.sqrt_le_sqrt hMA) (Real.sqrt_le_sqrt hb)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have h₂ := mul_le_mul (Real.sqrt_le_sqrt ha) (Real.sqrt_le_sqrt hMB)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  linarith only [h₁, h₂, mul_comm (Real.sqrt ε) (Real.sqrt M)]

#print axioms overlap_le_of_total_error

end Journal.Testing
