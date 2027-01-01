import Article.Walsh

namespace OrthoColor
open Matrix
open scoped Matrix ComplexOrder
noncomputable section

variable {d : ℕ}
def tr (A : Op d) := A.trace.re

@[simp] theorem tr_one : tr (1 : Op d) = d := by simp [tr]
@[simp] theorem tr_add (A B : Op d) : tr (A+B) = tr A + tr B := by simp [tr]
@[simp] theorem tr_smul (r : ℝ) (A : Op d) : tr (r • A) = r * tr A := by
  rw [tr,tr,trace_smul,Complex.smul_re,smul_eq_mul]

@[simp] theorem tr_sum {I : Type} (S : Finset I) (f : I → Op d) :
    tr (∑ i ∈ S, f i) = ∑ i ∈ S, tr (f i) := by
  simp only [tr,Matrix.trace_sum,Complex.re_sum]

theorem tr_nonneg {A : Op d} (h : Aᴴ = A) : 0 ≤ tr (A*A) := by
  have e := (posSemidef_conjTranspose_mul_self A).trace_nonneg
  rw [h] at e
  exact (Complex.nonneg_iff.mp e).1

theorem tr_strict {A : Op d} (h : Aᴴ = A) (z : tr (A*A) = 0) : A = 0 := by
  apply Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp
  apply Complex.ext
  · rw [h]; exact z
  · exact (Complex.nonneg_iff.mp (posSemidef_conjTranspose_mul_self A).trace_nonneg).2.symm

end
end OrthoColor
