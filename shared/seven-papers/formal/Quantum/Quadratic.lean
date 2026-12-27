import Quantum.Theta

open scoped BigOperators Matrix ComplexConjugate ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open Matrix

namespace Quantum

variable {I H : Type*} [Fintype I] [DecidableEq I] [Fintype H] [DecidableEq H]
set_option linter.unusedSectionVars false

noncomputable def qform (A : Sq I) (x : I → ℂ) : ℝ :=
  (star x ⬝ᵥ (A *ᵥ x)).re

@[simp] theorem qform_add (A B : Sq I) (x : I → ℂ) :
    qform (A + B) x = qform A x + qform B x := by
  simp [qform, add_mulVec, dotProduct_add, Complex.add_re]

@[simp] theorem qform_sub (A B : Sq I) (x : I → ℂ) :
    qform (A - B) x = qform A x - qform B x := by
  simp [qform, sub_mulVec, dotProduct_sub, Complex.sub_re]

@[simp] theorem qform_smul (c : ℝ) (A : Sq I) (x : I → ℂ) :
    qform ((c : ℂ) • A) x = c * qform A x := by
  simp [qform, smul_mulVec, dotProduct_smul, Complex.mul_re]

@[simp] theorem qform_real_smul (c : ℝ) (A : Sq I) (x : I → ℂ) :
    qform (c • A) x = c * qform A x := by
  simp [qform, smul_mulVec, dotProduct_smul, RCLike.real_smul_eq_coe_mul, Complex.mul_re]

@[simp] theorem qform_sum {J : Type*} (s : Finset J) (A : J → Sq I) (x : I → ℂ) :
    qform (∑ j ∈ s, A j) x = ∑ j ∈ s, qform (A j) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [qform]
  | insert a s ha ih => simp [ha, ih]

theorem qform_nonneg {A : Sq I} (h : A.PosSemidef) (x : I → ℂ) : 0 ≤ qform A x :=
  (Complex.nonneg_iff.mp (h.dotProduct_mulVec_nonneg x)).1

theorem psd_of_qform {A : Sq I} (hA : A.IsHermitian) (h : ∀ x, 0 ≤ qform A x) :
    A.PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg hA fun x => Complex.nonneg_iff.mpr ⟨h x, ?_⟩
  exact (isHermitian_iff_im_dotProduct_mulVec_eq_zero_of_complex.mp hA x).symm

theorem scalar_hermitian (c : ℝ) : (((c : ℂ) • (1 : Sq I))).IsHermitian := by
  simp [IsHermitian, conjTranspose_smul]

theorem op_le_of_qform {A : Sq I} {c : ℝ} (hc : 0 ≤ c) (hA : A.PosSemidef)
    (h : ∀ x, qform A x ≤ c * qform 1 x) : ‖A‖ ≤ c := by
  apply (op_le_iff hc hA).mpr
  exact psd_of_qform ((scalar_hermitian c).sub hA.isHermitian) (fun x => by simpa using h x)

theorem diag_bound_of_norm {A : Sq I} (hA : A.PosSemidef) (i : I) :
    (A i i).re ≤ ‖A‖ := by
  have h := (op_le_iff (norm_nonneg A) hA).mp le_rfl
  have hi := (Complex.nonneg_iff.mp ((Matrix.le_iff.mp h).diag_nonneg (i := i))).1
  simpa [Complex.sub_re, sub_nonneg] using hi

/-- Repeating a vector in the input blocks with scalar weights. -/
def weightedEmbedding (w : I → ℂ) : Matrix (H × I) H ℂ :=
  fun a b => if a.1 = b then w a.2 else 0

theorem compress_apply (w : I → ℂ) (A : Sq (H × I)) :
    (weightedEmbedding w)ᴴ * A * weightedEmbedding w =
      ∑ i, ∑ j, (conj (w i) * w j) • block A i j := by
  have hm (a b : H) (j : I) :
      ((weightedEmbedding w : Matrix (H × I) H ℂ)ᴴ * A : Matrix H (H × I) ℂ) a (b,j) =
        ∑ i, conj (w i) * A (a,i) (b,j) := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm]
    simp only [Matrix.conjTranspose_apply, weightedEmbedding, RCLike.star_def,
      apply_ite, map_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ext a b
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm]
  simp only [hm, weightedEmbedding, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.sum_mul, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, block]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem pair_compression (A : Sq (H × I)) (i j : I) (c : ℝ) :
    (weightedEmbedding (Pi.single i 1 + Pi.single j (c : ℂ)))ᴴ * A *
        weightedEmbedding (Pi.single i 1 + Pi.single j (c : ℂ)) =
      ((block A i i + (c : ℂ) • block A i j) +
        ((c : ℂ) • block A j i + ((c ^ 2 : ℝ) : ℂ) • block A j j)) := by
  rw [compress_apply]
  simp only [Pi.add_apply, map_add, add_mul, mul_add, add_smul, Finset.sum_add_distrib]
  simp only [Pi.single_apply, apply_ite, map_one, map_zero, Complex.conj_ofReal,
    ite_mul, zero_mul, mul_zero, ite_smul, zero_smul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, one_mul, mul_one,
    pow_two, one_smul, Complex.ofReal_mul]
  abel

theorem qform_signed_pair {A : Sq (H × I)} (hA : A.PosSemidef)
    {i j : I} (hij' : block A i j = block A j i) (x : H → ℂ) :
    |qform (block A i j) x| ≤ (qform (block A i i) x + qform (block A j j) x) / 2 := by
  have hp (c : ℝ) : 0 ≤ qform (block A i i) x + c * qform (block A i j) x +
      (c * qform (block A i j) x + c ^ 2 * qform (block A j j) x) := by
    have h := qform_nonneg
      (hA.conjTranspose_mul_mul_same (weightedEmbedding (Pi.single i 1 + Pi.single j (c : ℂ)))) x
    rw [pair_compression A i j c, ← hij'] at h
    simpa only [qform_add, qform_smul] using h
  have ha := hp 1
  have hb := hp (-1)
  rw [abs_le]
  constructor <;> nlinarith

end Quantum
