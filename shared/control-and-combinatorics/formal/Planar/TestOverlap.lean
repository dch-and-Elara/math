import Planar.ArcBound
import Planar.PairCorrection
import Planar.MatrixRepair
import Mathlib.Data.Fintype.BigOperators

namespace Journal.Planar

open Matrix Journal.KernelBound Journal.Shorting
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
private theorem tracePair_sub (T A B : Mat n) :
    tracePair T (A - B) = tracePair T A - tracePair T B := by
  simp only [tracePair, Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]

/-- A positive block with the required off-diagonal block must pay at least
the sum of the two ordered trace norms. The proof pairs with the support
of the positive part of the Hermitian off-diagonal matrix. -/
theorem traceNorm_pair_le_of_positive_block {X A B : Mat n}
    (hc : (Matrix.fromBlocks A (-X) (-Xᴴ) B).PosSemidef) :
    traceNorm X + traceNorm Xᴴ ≤ (Matrix.fromBlocks A (-X) (-Xᴴ) B).trace.re := by
  let H := offDiagonal X
  let Z := Matrix.fromBlocks A (-X) (-Xᴴ) B
  let G := Matrix.fromBlocks (1 : Mat n) 0 0 (-1 : Mat n)
  let Hpos := posPart H
  let Hneg := negPart H
  let P := supportProjection Hpos
  have hH := offDiagonal_hermitian X
  have hpS := supportProjection_hermitian Hpos
  have hpid := supportProjection_idem Hpos
  have hp : P.PosSemidef := by
    simpa only [P, hpS.eq, hpid] using Matrix.posSemidef_conjTranspose_mul_self P
  have hp₁ : P ≤ 1 := by
    have h := Matrix.posSemidef_conjTranspose_mul_self (1 - P)
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
      show Pᴴ = P from hpS.eq, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
      Matrix.one_mul, Matrix.one_mul, Matrix.mul_one, show P * P = P from hpid, sub_self, sub_zero] at h
    exact Matrix.le_iff.mpr h
  have hneg : P * Hneg = 0 := by
    have ho := supportProjection_orthogonal (CFC.posPart_nonneg H).posSemidef.isHermitian
      (CFC.posPart_mul_negPart H)
    calc
      _ = (P * supportProjection Hneg) * Hneg := by
        rw [Matrix.mul_assoc, supportProjection_supports]
      _ = _ := by rw [show P * supportProjection Hneg = 0 from ho, Matrix.zero_mul]
  have hPH : tracePair P H = Hpos.trace.re := by
    have hs := CFC.posPart_sub_negPart H hH.isSelfAdjoint
    change Hpos - Hneg = H at hs
    rw [← hs, tracePair_sub, tracePair, show P * Hpos = Hpos from supportProjection_supports _,
      show tracePair P Hneg = 0 by simp [tracePair, hneg], sub_zero]
  have hG : Gᴴ = G := by
    simp [G, Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_neg]
  have hflip : Gᴴ * Z * G = Z - H - H := by
    rw [hG]
    simp only [G, Z, Matrix.fromBlocks_multiply, Matrix.one_mul, Matrix.mul_one,
      Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
    ext (i | i) (j | j) <;> simp [H, offDiagonal]
  have hlow := tracePair_nonneg hp (hc.conjTranspose_mul_mul_same G)
  change 0 ≤ tracePair P (Gᴴ * Z * G) at hlow
  rw [hflip, tracePair_sub, tracePair_sub, hPH] at hlow
  have hu := tracePair_nonneg (show (1 - P).PosSemidef from Matrix.le_iff.mp hp₁) hc
  change 0 ≤ tracePair (1 - P) Z at hu
  rw [tracePair_comm, tracePair_sub, tracePair_comm Z P] at hu
  have hu' : tracePair Z 1 = Z.trace.re := by simp [tracePair]
  rw [hu'] at hu
  have he := trace_pairCorrection X
  rw [pairCorrection_eq_abs_add, CFC.abs_add_self _ hH.isSelfAdjoint, two_smul,
    Matrix.trace_add, Complex.add_re] at he
  change Hpos.trace.re + Hpos.trace.re = _ at he
  linarith only [hlow, hu, he]

private def columns (A B : Mat n) : Matrix n (n ⊕ n) ℂ :=
  Matrix.of fun v => Sum.elim (A v) (B v)

omit [DecidableEq n] in
private theorem columns_gram (A B : Mat n) :
    (columns A B)ᴴ * columns A B =
      Matrix.fromBlocks (Aᴴ * A) (Aᴴ * B) (Bᴴ * A) (Bᴴ * B) := by
  ext (i | i) (j | j) <;> rfl

private theorem trace_gram_test {T E : Mat n} (hT : T.PosSemidef) (hE : E.PosSemidef) :
    let M := CFC.sqrt E * CFC.sqrt T
    (Mᴴ * M).trace.re = tracePair T E := by
  dsimp only
  rw [Matrix.conjTranspose_mul, (CFC.sqrt_nonneg E).posSemidef.isHermitian.eq,
    (CFC.sqrt_nonneg T).posSemidef.isHermitian.eq, ← Matrix.mul_assoc,
    Matrix.mul_assoc (CFC.sqrt T), CFC.sqrt_mul_sqrt_self E hE.nonneg,
    Matrix.trace_mul_comm, ← Matrix.mul_assoc, CFC.sqrt_mul_sqrt_self T hT.nonneg]
  rfl

private theorem tracePair_below_total {T E : Mat n} (ht : T.PosSemidef) (he : E ≤ 1) :
    tracePair T E ≤ T.trace.re := by
  have := tracePair_nonneg ht (Matrix.le_iff.mp he)
  rwa [tracePair_sub, show tracePair T 1 = T.trace.re by simp [tracePair], sub_nonneg] at this

/-- The two test errors control the ordered pair's contribution. This form
requires neither a polar decomposition nor a trace-norm triangle inequality. -/
theorem test_bounds_pair_overlap (A B F : Mat n) (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hF : F.PosSemidef) (hF₁ : F ≤ 1) {s : ℝ} (hs : 0 < s) :
    traceNorm (CFC.sqrt A * CFC.sqrt B) + traceNorm (CFC.sqrt A * CFC.sqrt B)ᴴ ≤
      s ^ 2 * (A.trace.re + B.trace.re) +
        (s⁻¹) ^ 2 * (tracePair A (1 - F) + tracePair B F) := by
  let U := CFC.sqrt A
  let V := CFC.sqrt B
  let S := CFC.sqrt F
  let T := CFC.sqrt (1 - F)
  have hc : (1 - F).PosSemidef := Matrix.le_iff.mp hF₁
  have hU : Uᴴ = U := (CFC.sqrt_nonneg A).posSemidef.isHermitian.eq
  have hV : Vᴴ = V := (CFC.sqrt_nonneg B).posSemidef.isHermitian.eq
  have hS : Sᴴ = S := (CFC.sqrt_nonneg F).posSemidef.isHermitian.eq
  have hT : Tᴴ = T := (CFC.sqrt_nonneg (1 - F)).posSemidef.isHermitian.eq
  have hss : S * S = F := CFC.sqrt_mul_sqrt_self _ hF.nonneg
  have htt : T * T = 1 - F := CFC.sqrt_mul_sqrt_self _ hc.nonneg
  let C := columns (s • (S * U)) (-(s⁻¹ • (S * V)))
  let D := columns (s⁻¹ • (T * U)) (-(s • (T * V)))
  let G := Cᴴ * C + Dᴴ * D
  have hG : G.PosSemidef :=
    (Matrix.posSemidef_conjTranspose_mul_self C).add (Matrix.posSemidef_conjTranspose_mul_self D)
  have hcross :
      (s • (S * U))ᴴ * (-(s⁻¹ • (S * V))) +
        (s⁻¹ • (T * U))ᴴ * (-(s • (T * V))) = -(U * V) := by
    simp only [Matrix.conjTranspose_smul, star_trivial, Matrix.mul_neg, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hs.ne', inv_mul_cancel₀ hs.ne', one_smul,
      Matrix.conjTranspose_mul, hS, hT, hU, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc S S, ← Matrix.mul_assoc T T, hss, htt, ← neg_add, ← Matrix.mul_add,
      ← Matrix.add_mul, add_sub_cancel]
    simp
  let A' := (s • (S * U))ᴴ * (s • (S * U)) + (s⁻¹ • (T * U))ᴴ * (s⁻¹ • (T * U))
  let B' := (-(s⁻¹ • (S * V)))ᴴ * (-(s⁻¹ • (S * V))) + (-(s • (T * V)))ᴴ * (-(s • (T * V)))
  have hG' : G = Matrix.fromBlocks A' (-(U * V)) (-(U * V)ᴴ) B' := by
    simp only [G, C, D, columns_gram, Matrix.fromBlocks_add, A', B', hcross]
    congr 1
    have h := congrArg Matrix.conjTranspose hcross
    simpa only [Matrix.conjTranspose_add, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_neg] using h
  have hcost := traceNorm_pair_le_of_positive_block (hG' ▸ hG)
  rw [Matrix.trace_fromBlocks, Complex.add_re] at hcost
  have hcost' : A'.trace.re + B'.trace.re =
      s ^ 2 * (tracePair A F + tracePair B (1 - F)) +
      (s⁻¹) ^ 2 * (tracePair A (1 - F) + tracePair B F) := by
    have htA := trace_gram_test hA hF
    have htB := trace_gram_test hB hF
    have htAc := trace_gram_test hA hc
    have htBc := trace_gram_test hB hc
    change ((S * U)ᴴ * (S * U)).trace.re = _ at htA
    change ((S * V)ᴴ * (S * V)).trace.re = _ at htB
    change ((T * U)ᴴ * (T * U)).trace.re = _ at htAc
    change ((T * V)ᴴ * (T * V)).trace.re = _ at htBc
    simp only [A', B', Matrix.conjTranspose_smul, Matrix.conjTranspose_neg,
      Matrix.neg_mul, Matrix.mul_neg, smul_neg, neg_neg, star_trivial, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, Matrix.trace_add, Matrix.trace_smul, Complex.add_re, Complex.smul_re,
      smul_eq_mul, htA, htB, htAc, htBc]
    ring
  rw [hcost'] at hcost
  have hsucc := add_le_add (tracePair_below_total hA hF₁)
    (tracePair_below_total hB (by have h := hF.nonneg; exact sub_le_self _ h))
  exact hcost.trans (add_le_add (mul_le_mul_of_nonneg_left hsucc (sq_nonneg s)) le_rfl)

#print axioms Journal.Planar.traceNorm_pair_le_of_positive_block
#print axioms Journal.Planar.test_bounds_pair_overlap

set_option maxHeartbeats 1500000 in
open scoped Classical in
/-- Summing the two-effect bounds produces exactly the ordered error used by
the repair. All bounds depend on actual traces and test errors. -/
theorem repairError_le_weighted_tests {I : Type*} [Fintype I]
    (conflict : I → I → Prop) (hsym : ∀ i j, conflict i j ↔ conflict j i)
    (τ : I → Mat n) (hτ : ∀ i, (τ i).PosSemidef) (F : I → I → Mat n)
    (hF : ∀ i j, i ≠ j → conflict i j → (F i j).PosSemidef ∧ F i j ≤ 1)
    {s : ℝ} (hs : 0 < s) :
    2 * repairError conflict τ ≤
      ∑ p : I × I, if p.1 ≠ p.2 ∧ conflict p.1 p.2 then
        s ^ 2 * ((τ p.1).trace.re + (τ p.2).trace.re) +
          (s⁻¹) ^ 2 * (tracePair (τ p.1) (1 - F p.1 p.2) + tracePair (τ p.2) (F p.1 p.2))
        else 0 := by
  classical
  let f (p : I × I) := if p.1 ≠ p.2 ∧ conflict p.1 p.2 then
    traceNorm (CFC.sqrt (τ p.1) * CFC.sqrt (τ p.2)) else 0
  have hsum : (∑ p : I × I, f p) = repairError conflict τ := by
    unfold repairError orderedOverlap
    apply Finset.sum_congr rfl
    intro p _
    rw [(CFC.sqrt_nonneg (τ p.1)).posSemidef.isHermitian.eq]
  calc
    2 * repairError conflict τ = ∑ p : I × I, (f p + f p.swap) := by
      rw [← hsum, two_mul, Finset.sum_add_distrib]
      exact congrArg ((∑ p : I × I, f p) + ·) ((Equiv.prodComm I I).sum_comp f).symm
    _ ≤ _ := by
      apply Finset.sum_le_sum
      rintro ⟨i, j⟩ _
      change f (i, j) + f (j, i) ≤ _
      by_cases hc : i ≠ j ∧ conflict i j
      · have hc' : j ≠ i ∧ conflict j i := ⟨hc.1.symm, (hsym _ _).mp hc.2⟩
        have h := test_bounds_pair_overlap (τ i) (τ j) (F i j)
          (hτ i) (hτ j) (hF i j hc.1 hc.2).1 (hF i j hc.1 hc.2).2 hs
        rw [Matrix.conjTranspose_mul, (CFC.sqrt_nonneg (τ i)).posSemidef.isHermitian.eq,
          (CFC.sqrt_nonneg (τ j)).posSemidef.isHermitian.eq] at h
        simpa only [f, ite_eq_left hc, ite_eq_left hc'] using h
      · have hc' : ¬(j ≠ i ∧ conflict j i) := fun h => hc ⟨h.1.symm, (hsym _ _).mpr h.2⟩
        simp only [f, hc, hc', ite_false, add_zero, le_refl]

#print axioms Journal.Planar.repairError_le_weighted_tests

end Journal.Planar
