import Testing.Gentle

namespace Journal.Testing

open Matrix Journal.Shorting Journal.KernelBound
open scoped BigOperators ComplexOrder Matrix.Norms.L2Operator

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- For a Hermitian matrix, the trace norm is the sum of the absolute values
of its real eigenvalues. State differences in the gentle estimate are Hermitian. -/
noncomputable def hermitianTraceNorm (A : Mat n) (hA : A.IsHermitian) : ℝ :=
  ∑ i, |hA.eigenvalues i|

theorem traceNorm_sign_witness (A : Mat n) (hA : A.IsHermitian) :
    ∃ F : Mat n, F.IsHermitian ∧ F * F = 1 ∧ tracePair A F = hermitianTraceNorm A hA := by
  let d (i : n) : ℂ := if 0 ≤ hA.eigenvalues i then 1 else -1
  let D := Matrix.diagonal d
  let V : Mat n := diagonal (RCLike.ofReal ∘ hA.eigenvalues)
  let e := _root_.Unitary.conjStarAlgAut ℂ (Mat n) hA.eigenvectorUnitary
  have hetrace (B : Mat n) : (e B).trace = B.trace := by
    change (_root_.Unitary.conjStarAlgAut ℂ (Mat n) hA.eigenvectorUnitary B).trace = _
    rw [_root_.Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle, _root_.Unitary.coe_star_mul_self, one_mul]
  have hD : D.IsHermitian := by
    apply Matrix.isHermitian_diagonal_of_self_adjoint
    change star d = d
    funext i
    change star (d i) = d i
    by_cases h : 0 ≤ hA.eigenvalues i <;> simp [d, h]
  have hDD : D * D = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext i
    change d i * d i = 1
    by_cases h : 0 ≤ hA.eigenvalues i <;> simp [d, h]
  have hV : A = e V := hA.spectral_theorem
  refine ⟨e D, ?_, ?_, ?_⟩
  · change star (e D) = e D
    rw [← map_star, hD.star_eq]
  · rw [← map_mul, hDD, map_one]
  · unfold tracePair
    conv_lhs => rw [hV, ← map_mul, hetrace]
    change ((diagonal (RCLike.ofReal ∘ hA.eigenvalues) * diagonal d).trace).re = _
    rw [Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
    change (Complex.reAddGroupHom (∑ i, (RCLike.ofReal ∘ hA.eigenvalues) i * d i)) = _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    change (((hA.eigenvalues i : ℝ) : ℂ) * d i).re = |hA.eigenvalues i|
    by_cases hi : 0 ≤ hA.eigenvalues i
    · simp [d, hi, abs_of_nonneg hi]
    · simp [d, hi, abs_of_neg (lt_of_not_ge hi)]

/-- The trace-norm form of the gentle projection inequality, including
non-normalized states, singular states, and zero projections. -/
theorem gentle_traceNorm {A P : Mat n} (hA : A.PosSemidef)
    (hP : P.IsHermitian) (hPP : P * P = P) :
    hermitianTraceNorm (A - compress P A)
        (hA.isHermitian.sub (compress_posSemidef hP hA).isHermitian) ≤
      2 * Real.sqrt (A.trace.re * (leakage P A).trace.re) := by
  let hD := hA.isHermitian.sub (compress_posSemidef hP hA).isHermitian
  obtain ⟨F, hF, hFF, h⟩ := traceNorm_sign_witness (A - compress P A) hD
  have hF₁ : F * F ≼ 1 := hFF.symm ▸ loewner_refl (1 : Mat n)
  have hb := gentle_contraction hA hP hPP hF hF₁
  rw [h] at hb
  rw [trace_leakage hPP, Real.sqrt_mul (Complex.nonneg_iff.mp hA.trace_nonneg).1, ← mul_assoc]
  exact (le_abs_self _).trans hb

theorem gentle_traceNorm_sum {I : Type*} [Fintype I] (A P : I → Mat n)
    (hA : ∀ i, (A i).PosSemidef) (hP : ∀ i, (P i).IsHermitian)
    (hPP : ∀ i, P i * P i = P i) :
    (∑ i, hermitianTraceNorm (A i - compress (P i) (A i))
      ((hA i).isHermitian.sub (compress_posSemidef (hP i) (hA i)).isHermitian)) ≤
      2 * Real.sqrt ((∑ i, (A i).trace.re) * ∑ i, (leakage (P i) (A i)).trace.re) := by
  have h₁ (i : I) : 0 ≤ (A i).trace.re := (Complex.nonneg_iff.mp (hA i).trace_nonneg).1
  have h₂ (i : I) : 0 ≤ (leakage (P i) (A i)).trace.re :=
    (Complex.nonneg_iff.mp (leakage_posSemidef (hP i) (hA i)).trace_nonneg).1
  have h := Real.sum_sqrt_mul_sqrt_le Finset.univ h₁ h₂
  calc
    _ ≤ ∑ i, 2 * Real.sqrt ((A i).trace.re * (leakage (P i) (A i)).trace.re) :=
      Finset.sum_le_sum fun i _ => gentle_traceNorm (hA i) (hP i) (hPP i)
    _ ≤ _ := by
      rw [← Finset.mul_sum, Real.sqrt_mul (Finset.sum_nonneg (fun i _ => h₁ i))]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      simpa only [Real.sqrt_mul (h₁ _)] using h

#print axioms gentle_traceNorm
#print axioms gentle_traceNorm_sum

end Journal.Testing
