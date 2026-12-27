import Width.Spectral
import Width.Attainment
import Mathlib.Analysis.Subadditive

open Filter
open scoped Topology Matrix Matrix.Norms.Operator BigOperators

namespace Width

variable {L I : Type*} [Fintype L] [Nonempty L] [Fintype I] [DecidableEq I]

/-- A product of exactly n family members, with the latest factor on the left. -/
def finiteMatrixWord (A : L → Matrix I I ℝ) {n : ℕ} (w : Fin n → L) : Matrix I I ℝ :=
  matrixWord (fun j => if hj : j < n then A (w ⟨j,hj⟩) else 0) n

theorem finiteMatrixWord_eq (A : L → Matrix I I ℝ) (a : ℕ → L) (n : ℕ) :
    finiteMatrixWord A (fun j : Fin n => a j.val) = matrixWord (A ∘ a) n := by
  apply matrixWord_congr_prefix
  intro j hj
  simp [hj, Function.comp_apply]

/-- The largest induced infinity norm of a product of length n. -/
noncomputable def maxProductNorm (A : L → Matrix I I ℝ) (n : ℕ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun w : Fin n → L => ‖finiteMatrixWord A w‖)

theorem maxProductNorm_attained (A : L → Matrix I I ℝ) (n : ℕ) :
    ∃ a : ℕ → L, maxProductNorm A n = ‖matrixWord (A ∘ a) n‖ := by
  classical
  obtain ⟨w, _, h⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun w : Fin n → L => ‖finiteMatrixWord A w‖)
  let a : ℕ → L := fun j => if hj : j < n then w ⟨j,hj⟩ else Classical.choice ‹Nonempty L›
  refine ⟨a,h.trans ?_⟩
  congr 1
  rw [← finiteMatrixWord_eq]
  congr 1
  funext j
  simp [a,j.isLt]

theorem productNorm_le_max (A : L → Matrix I I ℝ) (a : ℕ → L) (n : ℕ) :
    ‖matrixWord (A ∘ a) n‖ ≤ maxProductNorm A n := by
  rw [← finiteMatrixWord_eq]
  exact Finset.le_sup' (fun w : Fin n → L => ‖finiteMatrixWord A w‖) (Finset.mem_univ _)

theorem maxProductNorm_nonnegative (A : L → Matrix I I ℝ) (n : ℕ) : 0 ≤ maxProductNorm A n := by
  obtain ⟨a,ha⟩ := maxProductNorm_attained A n
  rw [ha]
  exact norm_nonneg _

theorem maxProductNorm_submultiplicative (A : L → Matrix I I ℝ) :
    Submultiplicative (maxProductNorm A) := by
  intro m n
  obtain ⟨a,ha⟩ := maxProductNorm_attained A (m+n)
  rw [ha,matrixWord_add]
  apply (norm_mul_le _ _).trans
  rw [mul_comm]
  exact mul_le_mul (productNorm_le_max A a m)
    (productNorm_le_max A (fun j => a (m+j)) n) (norm_nonneg _) (maxProductNorm_nonnegative A _)

/-- Standard joint spectral radius, using the induced infinity matrix norm. -/
noncomputable def jointSpectralRadius (A : L → Matrix I I ℝ) : ℝ :=
  (maxProductNorm_submultiplicative A).lim

theorem tendsto_jointSpectralRadius (A : L → Matrix I I ℝ) :
    Tendsto (fun n => maxProductNorm A n ^ (n : ℝ)⁻¹) atTop (𝓝 (jointSpectralRadius A)) :=
  (maxProductNorm_submultiplicative A).tendsto_lim (maxProductNorm_nonnegative A)

theorem jointSpectralRadius_pow_le_max (A : L → Matrix I I ℝ) (n : ℕ) (hn : 0 < n)
    (hr : 0 ≤ jointSpectralRadius A) :
    (jointSpectralRadius A)^n ≤ maxProductNorm A n := by
  have h := (maxProductNorm_submultiplicative A).lim_le_rpow
    (maxProductNorm_nonnegative A) hn.ne'
  have h' := Real.rpow_le_rpow hr h (Nat.cast_nonneg (α := ℝ) n)
  rw [Real.rpow_natCast, Real.rpow_inv_rpow (maxProductNorm_nonnegative A n)
    (Nat.cast_ne_zero.mpr hn.ne')] at h'
  exact h'

end Width

