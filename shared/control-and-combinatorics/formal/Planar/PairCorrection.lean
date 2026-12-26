import KernelBound.PositiveMatrices
import Mathlib.LinearAlgebra.Matrix.Trace

namespace Journal.Planar

open Matrix
open scoped BigOperators MatrixOrder Matrix.Norms.L2Operator ComplexOrder

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- The trace norm, via the positive square root of the Gram matrix. -/
noncomputable def traceNorm (X : Matrix m n ℂ) : ℝ :=
  (CFC.sqrt (Xᴴ * X)).trace.re

omit [DecidableEq m] in
theorem traceNorm_nonneg (X : Matrix m n ℂ) : 0 ≤ traceNorm X :=
  (Complex.nonneg_iff.mp ((CFC.sqrt_nonneg (Xᴴ * X)).posSemidef.trace_nonneg)).1

omit [DecidableEq m] [DecidableEq n] in
theorem traceReal_mul_comm (A : Matrix m n ℂ) (B : Matrix n m ℂ) :
    (A * B).trace.re = (B * A).trace.re :=
  congrArg Complex.re (Matrix.trace_mul_comm A B)

theorem blockDiag_posSemidef {A : Matrix m m ℂ} {B : Matrix n n ℂ}
    (ha : A.PosSemidef) (hb : B.PosSemidef) :
    (Matrix.fromBlocks A 0 0 B).PosSemidef := by
  let RA := CFC.sqrt A
  let RB := CFC.sqrt B
  have ha' : RAᴴ = RA := (CFC.sqrt_nonneg A).posSemidef.isHermitian.eq
  have hb' : RBᴴ = RB := (CFC.sqrt_nonneg B).posSemidef.isHermitian.eq
  have h := Matrix.posSemidef_conjTranspose_mul_self (Matrix.fromBlocks RA 0 0 RB)
  simpa only [Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_zero, ha', hb',
    Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
    show RA * RA = A from CFC.sqrt_mul_sqrt_self A ha.nonneg,
    show RB * RB = B from CFC.sqrt_mul_sqrt_self B hb.nonneg] using h

/-- Replace the SVD expression by the equivalent block formula in terms of the
two positive moduli. This definition works also for singular matrices. -/
noncomputable def pairCorrection (X : Matrix m n ℂ) : Matrix (m ⊕ n) (m ⊕ n) ℂ :=
  Matrix.fromBlocks (CFC.sqrt (X * Xᴴ)) (-X) (-Xᴴ) (CFC.sqrt (Xᴴ * X))

def offDiagonal (X : Matrix m n ℂ) : Matrix (m ⊕ n) (m ⊕ n) ℂ :=
  Matrix.fromBlocks 0 (-X) (-Xᴴ) 0

omit [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] in
theorem offDiagonal_hermitian (X : Matrix m n ℂ) : (offDiagonal X).IsHermitian := by
  change (offDiagonal X)ᴴ = offDiagonal X
  simp [offDiagonal, Matrix.fromBlocks_conjTranspose]

theorem pairCorrection_eq_abs_add (X : Matrix m n ℂ) :
    pairCorrection X = CFC.abs (offDiagonal X) + offDiagonal X := by
  let H := offDiagonal X
  let D : Matrix (m ⊕ n) (m ⊕ n) ℂ :=
    Matrix.fromBlocks (CFC.sqrt (X * Xᴴ)) 0 0 (CFC.sqrt (Xᴴ * X))
  have hH : H.IsHermitian := offDiagonal_hermitian X
  have hD : D.PosSemidef :=
    blockDiag_posSemidef (CFC.sqrt_nonneg _).posSemidef (CFC.sqrt_nonneg _).posSemidef
  have hsq : D * D = Hᴴ * H := by
    rw [hH.eq]
    simp only [D, H, offDiagonal, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
      add_zero, zero_add, Matrix.neg_mul, Matrix.mul_neg, neg_neg, neg_zero,
      CFC.sqrt_mul_sqrt_self _ (Matrix.posSemidef_self_mul_conjTranspose X).nonneg,
      CFC.sqrt_mul_sqrt_self _ (Matrix.posSemidef_conjTranspose_mul_self X).nonneg]
  have habs : CFC.abs H = D := by
    change CFC.sqrt (Hᴴ * H) = D
    exact CFC.sqrt_unique hsq hD.nonneg
  change _ = CFC.abs H + H
  rw [habs]
  simp only [D, H, offDiagonal, pairCorrection, Matrix.fromBlocks_add, add_zero, zero_add]

theorem pairCorrection_posSemidef (X : Matrix m n ℂ) : (pairCorrection X).PosSemidef := by
  apply Matrix.nonneg_iff_posSemidef.mp
  rw [pairCorrection_eq_abs_add, CFC.abs_add_self _ (offDiagonal_hermitian X).isSelfAdjoint, two_smul]
  exact add_nonneg (CFC.posPart_nonneg _) (CFC.posPart_nonneg _)

theorem trace_pairCorrection (X : Matrix m n ℂ) :
    (pairCorrection X).trace.re = traceNorm X + traceNorm Xᴴ := by
  rw [pairCorrection, Matrix.trace_fromBlocks, Complex.add_re, add_comm]
  simp only [traceNorm, Matrix.conjTranspose_conjTranspose]

theorem pairCorrection_offdiag (X : Matrix m n ℂ) (a : m) (b : n) :
    pairCorrection X (.inl a) (.inr b) = -X a b := rfl

#print axioms Journal.Planar.pairCorrection_posSemidef
#print axioms Journal.Planar.trace_pairCorrection

end Journal.Planar
