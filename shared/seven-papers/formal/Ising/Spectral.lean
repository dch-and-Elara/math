import Ising.Finite
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.Analysis.Real.Sqrt

namespace Ising

set_option maxHeartbeats 1000000

open Finset
open scoped BigOperators RealInnerProductSpace

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def matrixOp (M : Matrix ι ι ℝ) :
    EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
  M.toEuclideanLin.toContinuousLinearMap

noncomputable def matrixNorm (M : Matrix ι ι ℝ) : ℝ := ‖matrixOp M‖

noncomputable def quad (M : Matrix ι ι ℝ) (a : ι → ℝ) : ℝ :=
  ∑ i, a i * ∑ j, M i j * a j

lemma isHermitian_of_symm (M : Matrix ι ι ℝ) (h : ∀ i j, M i j = M j i) :
    M.IsHermitian := by
  ext i j
  simpa using h j i

lemma quad_inner (M : Matrix ι ι ℝ) (a : EuclideanSpace ℝ ι) :
    quad M (WithLp.ofLp a) = ⟪matrixOp M a, a⟫ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  simp only [matrixOp, LinearMap.coe_toContinuousLinearMap', Matrix.ofLp_toLpLin,
    star_trivial]
  unfold quad dotProduct
  apply sum_congr rfl
  intro i _
  exact mul_comm _ _

lemma sumSq_norm (a : EuclideanSpace ℝ ι) :
    ∑ i, (WithLp.ofLp a i)^2 = ‖a‖^2 := by
  rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, pow_two]

lemma quad_le_of_eigen (M : Matrix ι ι ℝ) (hM : M.IsHermitian) (a : ι → ℝ) {c : ℝ}
    (h : ∀ (r : ℝ) (v : EuclideanSpace ℝ ι), v ≠ 0 →
      M.toEuclideanLin v = r • v → r ≤ c) :
    quad M a ≤ c * ∑ i, (a i)^2 := by
  let L := M.toEuclideanLin
  have hL : L.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hM
  have hn : Module.finrank ℝ (EuclideanSpace ℝ ι) = Fintype.card ι := finrank_euclideanSpace
  let b := hL.eigenvectorBasis hn
  let v : EuclideanSpace ℝ ι := WithLp.toLp 2 a
  change quad M (WithLp.ofLp v) ≤ c * ∑ i, (WithLp.ofLp v i)^2
  rw [quad_inner, sumSq_norm]
  change ⟪L v, v⟫ ≤ c * ‖v‖^2
  have hdiag (i : Fin (Fintype.card ι)) :
      b.repr (L v) i = hL.eigenvalues hn i * b.repr v i :=
    hL.eigenvectorBasis_apply_self_apply hn v i
  calc
    ⟪L v, v⟫ = ⟪b.repr (L v), b.repr v⟫ := (b.repr.inner_map_map (L v) v).symm
    _ = ∑ i, (hL.eigenvalues hn i) * (b.repr v i)^2 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [star_trivial, dotProduct]
      apply sum_congr rfl
      intro i _
      change b.repr v i * b.repr (L v) i = _
      rw [hdiag]
      ring
    _ ≤ ∑ i, c * (b.repr v i)^2 := by
      apply sum_le_sum
      intro i _
      exact mul_le_mul_of_nonneg_right
        (h _ (b i) (b.orthonormal.ne_zero i) (hL.apply_eigenvectorBasis hn i)) (sq_nonneg _)
    _ = c * ‖v‖^2 := by
      rw [← mul_sum]
      exact congrArg (fun x : ℝ ↦ c * x)
        ((sumSq_norm (b.repr v)).trans (congrArg (fun x : ℝ ↦ x^2) (b.repr.norm_map v)))

lemma quad_le_norm (M : Matrix ι ι ℝ) (a : ι → ℝ) :
    quad M a ≤ matrixNorm M * ∑ i, (a i)^2 := by
  let v : EuclideanSpace ℝ ι := WithLp.toLp 2 a
  change quad M (WithLp.ofLp v) ≤ matrixNorm M * ∑ i, (WithLp.ofLp v i)^2
  rw [quad_inner, sumSq_norm]
  calc
    _ ≤ ‖matrixOp M v‖ * ‖v‖ := real_inner_le_norm _ _
    _ ≤ _ := by unfold matrixNorm; rw [pow_two, ← mul_assoc]; gcongr; exact (matrixOp M).le_opNorm v

lemma norm_le_of_quad (M : Matrix ι ι ℝ) (hM : M.IsHermitian) {c : ℝ}
    (hc : 0 ≤ c) (h : ∀ a, |quad M a| ≤ c * ∑ i, (a i)^2) : matrixNorm M ≤ c := by
  unfold matrixNorm
  rw [ContinuousLinearMap.norm_eq_iSup_rayleighQuotient _ (Matrix.isSymmetric_toEuclideanLin_iff.mpr hM)]
  apply ciSup_le
  intro a
  by_cases ha : a = 0
  · simpa [ha] using hc
  rw [ContinuousLinearMap.rayleighQuotient, ContinuousLinearMap.reApplyInnerSelf_apply,
    RCLike.re_to_real, abs_div, abs_of_nonneg (sq_nonneg (‖a‖)), div_le_iff₀
      (sq_pos_of_pos (norm_pos_iff.mpr ha)), ← quad_inner, ← sumSq_norm]
  exact h _

noncomputable def weighted (M : Matrix ι ι ℝ) (p : ι → ℝ) : Matrix ι ι ℝ :=
  fun i j ↦ Real.sqrt (p i) * M i j * Real.sqrt (p j)

lemma weighted_hermitian (M : Matrix ι ι ℝ) (p : ι → ℝ)
    (hM : ∀ i j, M i j = M j i) : (weighted M p).IsHermitian := by
  apply isHermitian_of_symm
  intro i j
  simp only [weighted, hM i j]
  ring

lemma weighted_quad (M : Matrix ι ι ℝ) (p a : ι → ℝ) :
    quad (weighted M p) a = quad M (fun i ↦ Real.sqrt (p i) * a i) := by
  unfold quad weighted
  apply sum_congr rfl
  intro i _
  simp only [mul_sum]
  apply sum_congr rfl
  intro j _
  ring

lemma weighted_norm_le (M : Matrix ι ι ℝ) (p : ι → ℝ) {δ : ℝ}
    (hM : ∀ i j, M i j = M j i) (hP : ∀ a, 0 ≤ quad M a)
    (hp : ∀ i, 0 ≤ p i) (hδ : 0 ≤ δ) (hpδ : ∀ i, p i ≤ δ) :
    matrixNorm (weighted M p) ≤ δ * matrixNorm M := by
  apply norm_le_of_quad _ (weighted_hermitian M p hM) (mul_nonneg hδ (norm_nonneg _))
  intro a
  rw [weighted_quad, abs_of_nonneg (hP _)]
  apply (quad_le_norm M _).trans
  rw [mul_comm δ, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  rw [mul_pow, Real.sq_sqrt (hp i)]
  exact mul_le_mul_of_nonneg_right (hpδ i) (sq_nonneg _)

/-- The component inequality controls the eigenvalue even when some sites have
zero revealment. Only positive revealment is used in the change of variables. -/
theorem eigenvalue_le_weighted (M : Matrix ι ι ℝ) (p l : ι → ℝ) {lam : ℝ}
    (hlam : 0 < lam) (hp : ∀ i, 0 ≤ p i) (hl : ∀ i, 0 ≤ l i)
    (hl' : ∃ i, l i ≠ 0)
    (h : ∀ i, lam * l i ≤ p i * ∑ j, M i j * l j) :
    lam ≤ matrixNorm (weighted M p) := by
  let z i := l i / Real.sqrt (p i)
  have hznon i : 0 ≤ z i := div_nonneg (hl i) (Real.sqrt_nonneg _)
  have hz i : Real.sqrt (p i) * z i = l i := by
    by_cases hi : p i = 0
    · have hi' := h i
      rw [hi, zero_mul] at hi'
      have : l i = 0 := le_antisymm (nonpos_of_mul_nonpos_right hi' hlam) (hl i)
      simp [z, hi, this]
    · have hh : Real.sqrt (p i) ≠ 0 := (Real.sqrt_pos_of_pos
        (lt_of_le_of_ne (hp i) (Ne.symm hi))).ne'
      dsimp [z]
      field_simp
  have hcomp i : lam * z i ≤ ∑ j, weighted M p i j * z j := by
    have he : (∑ j, weighted M p i j * z j) = Real.sqrt (p i) * ∑ j, M i j * l j := by
      rw [mul_sum]
      apply sum_congr rfl
      intro j _
      simp only [weighted, mul_assoc, hz]
    rw [he]
    by_cases hi : p i = 0
    · simp [z, hi]
    · have hh := Real.sqrt_pos_of_pos (lt_of_le_of_ne (hp i) (Ne.symm hi))
      apply le_of_mul_le_mul_left _ hh
      rw [mul_left_comm, hz, ← mul_assoc, Real.mul_self_sqrt (hp i)]
      exact h i
  have hsum : lam * ∑ i, z i ^ 2 ≤ quad (weighted M p) z := by
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    simpa [pow_two, mul_left_comm lam, mul_assoc] using
      mul_le_mul_of_nonneg_left (hcomp i) (hznon i)
  have hpos : 0 < ∑ i, z i ^ 2 := by
    obtain ⟨i, hi⟩ := hl'
    have hzi : z i ≠ 0 := fun e ↦ hi (by rw [← hz i, e, mul_zero])
    exact (sq_pos_of_ne_zero hzi).trans_le
      (single_le_sum (fun j _ ↦ sq_nonneg (z j)) (mem_univ i))
  exact le_of_mul_le_mul_right (hsum.trans (quad_le_norm _ _)) hpos

end Ising
