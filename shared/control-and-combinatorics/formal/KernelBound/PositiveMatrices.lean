import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Journal.KernelBound

open scoped BigOperators MatrixOrder ComplexOrder
open Matrix

variable {n I : Type*} [Fintype n] [DecidableEq n]

section OperatorNorm

open scoped Matrix.Norms.L2Operator

/-- The trace pairing of positive semidefinite matrices is nonnegative.
    The factors need not commute. -/
theorem trace_mul_nonneg {𝕜 : Type*} [RCLike 𝕜] {A B : Matrix n n 𝕜}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : 0 ≤ (A * B).trace := by
  let S := CFC.sqrt A
  have hS : S.PosSemidef := (CFC.sqrt_nonneg A).posSemidef
  have hSq : S * S = A := CFC.sqrt_mul_sqrt_self A hA.nonneg
  have h := (hB.conjTranspose_mul_mul_same S).trace_nonneg
  rw [hS.isHermitian.eq, Matrix.trace_mul_cycle, hSq] at h
  exact h

/-- The real trace of a product, preserving the manuscript's order of factors. -/
def tracePair (A B : Matrix n n ℂ) : ℝ := (A * B).trace.re

theorem tracePair_nonneg {A B : Matrix n n ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ tracePair A B := (Complex.nonneg_iff.mp (trace_mul_nonneg hA hB)).1

omit [DecidableEq n] in
theorem tracePair_comm (A B : Matrix n n ℂ) : tracePair A B = tracePair B A :=
  congrArg Complex.re (Matrix.trace_mul_comm A B)

omit [DecidableEq n] in
theorem tracePair_sum_left {ι : Type*} (s : Finset ι) (A : ι → Matrix n n ℂ) (B : Matrix n n ℂ) :
    tracePair (∑ i ∈ s, A i) B = ∑ i ∈ s, tracePair (A i) B := by
  simp only [tracePair, Matrix.sum_mul, Matrix.trace_sum]
  exact map_sum Complex.reAddGroupHom _ _

omit [DecidableEq n] in
theorem tracePair_sum_right {ι : Type*} (s : Finset ι) (A : Matrix n n ℂ) (B : ι → Matrix n n ℂ) :
    tracePair A (∑ i ∈ s, B i) = ∑ i ∈ s, tracePair A (B i) := by
  simp only [tracePair, Matrix.mul_sum, Matrix.trace_sum]
  exact map_sum Complex.reAddGroupHom _ _

omit [DecidableEq n] in
theorem tracePair_smul_left (r : ℝ) (A B : Matrix n n ℂ) :
    tracePair (r • A) B = r * tracePair A B := by
  rw [tracePair, Matrix.smul_mul, Matrix.trace_smul, Complex.smul_re]
  rfl

omit [DecidableEq n] in
theorem tracePair_smul_right (r : ℝ) (A B : Matrix n n ℂ) :
    tracePair A (r • B) = r * tracePair A B := by
  rw [tracePair_comm, tracePair_smul_left, tracePair_comm B A]

theorem tracePair_sqrt_diag {A : Matrix n n ℂ} (hA : A.PosSemidef) :
    tracePair (CFC.sqrt A) (CFC.sqrt A) = A.trace.re := by
  rw [tracePair, CFC.sqrt_mul_sqrt_self A hA.nonneg]

/-- The operator-monotone square root provides the comparison with the common state. -/
theorem trace_le_tracePair_sqrt {A R : Matrix n n ℂ} (hA : A.PosSemidef) (hAR : A ≤ R) :
    A.trace.re ≤ tracePair (CFC.sqrt A) (CFC.sqrt R) := by
  have hdiff : (CFC.sqrt R - CFC.sqrt A).PosSemidef :=
    Matrix.le_iff.mp (CFC.sqrt_le_sqrt A R hAR)
  have hpos : (CFC.sqrt A).PosSemidef := (CFC.sqrt_nonneg A).posSemidef
  have h := tracePair_nonneg hpos hdiff
  rw [tracePair, Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re] at h
  calc
    A.trace.re = tracePair (CFC.sqrt A) (CFC.sqrt A) := (tracePair_sqrt_diag hA).symm
    _ ≤ tracePair (CFC.sqrt A) (CFC.sqrt R) := sub_nonneg.mp h

end OperatorNorm

section Frobenius

open scoped Matrix.Norms.Frobenius

omit [DecidableEq n] in
theorem tracePair_sq_le (A B : Matrix n n ℂ) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    tracePair A B ^ 2 ≤ tracePair A A * tracePair B B := by
  have hna : tracePair A A = ‖A‖ ^ 2 := by
    have h : ((‖A‖ ^ 2 : ℝ) : ℂ) = (A * A).trace := by
      have h' := Matrix.frobenius_norm_sq_eq_trace A
      rw [hA.eq] at h'
      rw [Complex.ofReal_pow]
      exact h'
    exact (congrArg Complex.re h).symm
  have hnb : tracePair B B = ‖B‖ ^ 2 := by
    have h : ((‖B‖ ^ 2 : ℝ) : ℂ) = (B * B).trace := by
      have h' := Matrix.frobenius_norm_sq_eq_trace B
      rw [hB.eq] at h'
      rw [Complex.ofReal_pow]
      exact h'
    exact (congrArg Complex.re h).symm
  have h := (Complex.abs_re_le_norm (A * B).trace).trans
    (Matrix.norm_trace_mul_le_frobenius_norm A B)
  rw [hna, hnb, ← mul_pow, ← sq_abs (tracePair A B)]
  exact pow_le_pow_left₀ (abs_nonneg _) h 2

end Frobenius

section Gram

variable [Fintype I]

def traceGram (A : I → Matrix n n ℂ) : Matrix I I ℝ :=
  Matrix.of fun i j => tracePair (A i) (A j)

omit [DecidableEq n] in
theorem traceGram_posSemidef (A : I → Matrix n n ℂ) (hA : ∀ i, (A i).IsHermitian) :
    (traceGram A).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x => ?_⟩
  · ext i j
    exact tracePair_comm _ _
  let S := ∑ i, x i • A i
  have hS : S.IsHermitian := by
    change (∑ i, x i • A i)ᴴ = ∑ i, x i • A i
    rw [Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [Matrix.conjTranspose_smul, star_trivial, (hA i).eq]
  have hn : 0 ≤ tracePair S S := by
    have h := (Matrix.posSemidef_conjTranspose_mul_self S).trace_nonneg
    rw [hS.eq] at h
    exact (Complex.nonneg_iff.mp h).1
  convert hn using 1
  simp only [S, tracePair_sum_left, tracePair_sum_right, tracePair_smul_left, tracePair_smul_right,
    dotProduct, Matrix.mulVec, star_trivial, traceGram, of_apply, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

end Gram

end Journal.KernelBound

#print axioms Journal.KernelBound.trace_mul_nonneg
#print axioms Journal.KernelBound.trace_le_tracePair_sqrt
#print axioms Journal.KernelBound.tracePair_sq_le
#print axioms Journal.KernelBound.traceGram_posSemidef
