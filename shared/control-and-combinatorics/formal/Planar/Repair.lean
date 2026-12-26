import Planar.PairCorrection
import Shorting.Reference
import KernelBound.Steering
import Mathlib.Data.Fintype.BigOperators

namespace Journal.Planar

open Matrix Journal.Shorting Journal.KernelBound
open scoped BigOperators MatrixOrder Matrix.Norms.L2Operator ComplexOrder

variable {I n m : Type*} [Fintype I] [DecidableEq I] [Fintype n] [DecidableEq n]
  [Fintype m] [DecidableEq m]

private def stack {k : Type*} (A : Matrix n k ℂ) (B : Matrix m k ℂ) : Matrix (n ⊕ m) k ℂ :=
  Matrix.of (Sum.elim A B)

omit [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] in
private theorem stack_state {k : Type*} [Fintype k] (A : Matrix n k ℂ) (B : Matrix m k ℂ) :
    stack A B * (stack A B)ᴴ = Matrix.fromBlocks (A * Aᴴ) (A * Bᴴ) (B * Aᴴ) (B * Bᴴ) := by
  ext (i | i) (j | j) <;> rfl

omit [DecidableEq n] [DecidableEq m] in
private theorem stack_cross {k l : Type*} (A : Matrix n k ℂ) (B : Matrix m k ℂ)
    (C : Matrix n l ℂ) (D : Matrix m l ℂ) :
    (stack A B)ᴴ * stack C D = Aᴴ * C + Bᴴ * D := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.conjTranspose_apply, Fintype.sum_sum_type]
  rfl

private theorem blockDiag_mono {A A' : Mat n} {B B' : Mat m}
    (ha : A ≤ A') (hb : B ≤ B') :
    Matrix.fromBlocks A 0 0 B ≤ Matrix.fromBlocks A' 0 0 B' := by
  apply Matrix.le_iff.mpr
  convert blockDiag_posSemidef (Matrix.le_iff.mp ha) (Matrix.le_iff.mp hb) using 1
  ext (i | i) (j | j) <;> simp

private theorem weighted_compressions {A P : Mat n} (hA : A.PosSemidef)
    (hP : P.IsHermitian) {κ : ℝ} (hκ : 0 < κ) :
    A ≤ (1 + κ) • compress P A + (1 + κ⁻¹) • leakage P A := by
  change A ≼ _
  apply loewner_of_quad_le hA.isHermitian
    (((compress_posSemidef hP hA).smul (by positivity)).add
      ((leakage_posSemidef hP hA).smul (by positivity))).isHermitian
  intro x
  have hQ := (Matrix.isHermitian_one.sub hP).eq
  have hl := quad_congruence A P x
  have hr := quad_congruence A (1 - P) x
  rw [hP.eq] at hl
  rw [hQ] at hr
  simp only [quad_add, quad_smul, compress, leakage]
  rw [hl, hr]
  simp only [quad_factor hA]
  let R := (factor A hA).toEuclideanLin
  have hs : P.toEuclideanLin x + (1 - P).toEuclideanLin x = x := by
    rw [← LinearMap.add_apply, ← map_add, add_sub_cancel, Matrix.toLpLin_one, LinearMap.id_apply]
  simpa only [R, ← map_add, hs] using norm_add_sq_le hκ (R (P.toEuclideanLin x))
    (R ((1 - P).toEuclideanLin x))

private theorem stack_bound {k : Type*} [Fintype k]
    (U : Matrix n k ℂ) (R : Matrix m k ℂ) {κ : ℝ} (hκ : 0 < κ) :
    stack U R * (stack U R)ᴴ ≤
      Matrix.fromBlocks ((1 + κ) • (U * Uᴴ)) 0 0 ((1 + κ⁻¹) • (R * Rᴴ)) := by
  let P : Mat (n ⊕ m) := Matrix.fromBlocks 1 0 0 0
  have hp : P.IsHermitian := by
    change Pᴴ = P
    simp [P, Matrix.fromBlocks_conjTranspose]
  have hQ : 1 - P = (Matrix.fromBlocks 0 0 0 1 : Mat (n ⊕ m)) := by
    ext (i | i) (j | j) <;> simp [P, Matrix.one_apply]
  have h := weighted_compressions (Matrix.posSemidef_self_mul_conjTranspose (stack U R)) hp hκ
  rw [stack_state] at h ⊢
  convert h using 1
  simp only [compress, leakage, P, hQ, Matrix.fromBlocks_multiply, Matrix.one_mul, Matrix.mul_one,
    Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, Matrix.fromBlocks_smul,
    smul_zero, Matrix.fromBlocks_add]

private noncomputable def capColumn (C : Mat (I × n)) (i : I) : Matrix (I × n) n ℂ :=
  (CFC.sqrt C).submatrix id (i, ·)

private theorem capColumn_gram (C : Mat (I × n)) (hc : C.PosSemidef) (i j : I) :
    (capColumn C i)ᴴ * capColumn C j = C.submatrix (i, ·) (j, ·) := by
  rw [capColumn, capColumn, Matrix.conjTranspose_submatrix,
    ← Matrix.submatrix_mul _ _ _ id _ Function.bijective_id]
  rw [(CFC.sqrt_nonneg C).posSemidef.isHermitian.eq, CFC.sqrt_mul_sqrt_self C hc.nonneg]

private theorem capColumn_trace (C : Mat (I × n)) (hc : C.PosSemidef) :
    ∑ i : I, (capColumn C i * (capColumn C i)ᴴ).trace.re = C.trace.re := by
  calc
    _ = ∑ i : I, (∑ j : n, C (i, j) (i, j)).re := by
      apply Finset.sum_congr rfl
      intro i _
      rw [traceReal_mul_comm, capColumn_gram C hc]
      rfl
    _ = C.trace.re := by
      rw [Matrix.trace, Fintype.sum_prod_type]
      exact (map_sum Complex.reAddGroupHom _ _).symm

/-- Complete a Gram correction to enlarged states on the original receiver
space plus the correction space. The products of forbidden states vanish. -/
theorem repair_of_correction (conflict : I → I → Prop) (ρ : Mat n) (τ : I → Mat n)
    (hρ : ρ.PosSemidef) (hτ : ∀ i, (τ i).PosSemidef) (hdom : ∀ i, τ i ≤ ρ)
    (C : Mat (I × n)) (hc : C.PosSemidef)
    (hcancel : ∀ i j, i ≠ j → conflict i j →
      C.submatrix (i, ·) (j, ·) = -(CFC.sqrt (τ i) * CFC.sqrt (τ j)))
    {κ : ℝ} (hκ : 0 < κ) :
    ∃ (ρ' : Mat (n ⊕ (I × n))) (τ' : I → Mat (n ⊕ (I × n))),
      ρ'.PosSemidef ∧ (∀ i, (τ' i).PosSemidef ∧ τ' i ≤ ρ' ∧ (τ i).trace.re ≤ (τ' i).trace.re) ∧
      (∀ i j, i ≠ j → conflict i j → τ' i * τ' j = 0) ∧
      ρ'.trace.re = (1 + κ) * ρ.trace.re + (1 + κ⁻¹) * C.trace.re := by
  let U := fun i => CFC.sqrt (τ i)
  let R := capColumn C
  let W (i : I) := stack (U i) (R i)
  let A (i : I) := R i * (R i)ᴴ
  let B := ∑ i, A i
  let ρ' := Matrix.fromBlocks ((1 + κ) • ρ) 0 0 ((1 + κ⁻¹) • B)
  have ha (i : I) : (A i).PosSemidef := Matrix.posSemidef_self_mul_conjTranspose _
  have hb : B.PosSemidef := Matrix.posSemidef_sum _ (fun i _ => ha i)
  have hu (i : I) : U i * (U i)ᴴ = τ i := by
    rw [(CFC.sqrt_nonneg (τ i)).posSemidef.isHermitian.eq,
      CFC.sqrt_mul_sqrt_self (τ i) (hτ i).nonneg]
  refine ⟨ρ', fun i => W i * (W i)ᴴ,
    blockDiag_posSemidef (hρ.smul (by positivity)) (hb.smul (by positivity)), ?_, ?_, ?_⟩
  · intro i
    refine ⟨Matrix.posSemidef_self_mul_conjTranspose _, ?_, ?_⟩
    · apply (stack_bound (U i) (R i) hκ).trans
      rw [hu]
      apply blockDiag_mono
      · exact smul_le_smul_of_nonneg_left (hdom i) (by positivity)
      · exact smul_le_smul_of_nonneg_left
          (Finset.single_le_sum (fun j _ => (ha j).nonneg) (Finset.mem_univ i)) (by positivity)
    · change (τ i).trace.re ≤ (stack (U i) (R i) * (stack (U i) (R i))ᴴ).trace.re
      rw [stack_state, Matrix.trace_fromBlocks, hu, Complex.add_re]
      exact le_add_of_nonneg_right (Complex.nonneg_iff.mp (ha i).trace_nonneg).1
  · intro i j hij hh
    have hz : (W i)ᴴ * W j = 0 := by
      simp only [W, stack_cross, R, capColumn_gram C hc, U,
        (CFC.sqrt_nonneg (τ i)).posSemidef.isHermitian.eq, hcancel i j hij hh, add_neg_cancel]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (W i)ᴴ, hz, Matrix.zero_mul, Matrix.mul_zero]
  · simp only [ρ', Matrix.trace_fromBlocks, Complex.add_re, Matrix.trace_smul, Complex.smul_re,
      B, Matrix.trace_sum]
    change _ + (1 + κ⁻¹) * Complex.reAddGroupHom _ = _
    rw [map_sum]
    change _ + (1 + κ⁻¹) * (∑ i, (capColumn C i * (capColumn C i)ᴴ).trace.re) = _
    rw [capColumn_trace C hc]
    rfl

#print axioms Journal.Planar.repair_of_correction

end Journal.Planar
