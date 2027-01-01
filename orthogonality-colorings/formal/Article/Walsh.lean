import Article.Walk

namespace OrthoColor
open Finset
open scoped symmDiff Matrix
noncomputable section
set_option maxHeartbeats 850000
variable {n d : ℕ}

def size (n : ℕ) : ℝ := (Fintype.card (Vertex n) : ℝ)
theorem size_pos (n : ℕ) : 0 < size n := by unfold size;positivity

theorem cancelχ (s : Vertex n) (h : s ≠ ∅) : ∑ x, χ s x = 0 := by
  obtain ⟨i,hi⟩ := ne_empty_iff_nonempty.mp h
  have e := Equiv.sum_comp (trans {i}) (χ s)
  have hi' : χ s {i} = -1 := by rw [χ_symm,χ_single,coord,ite_eq_left hi]
  change ∑ x, χ s (x ∆ {i}) = ∑ x, χ s x at e
  simp only [χ_diff,hi',mul_neg_one,sum_neg_distrib] at e
  linarith

theorem orthogonal (s t : Vertex n) :
    ∑ x, χ s x * χ t x = if s = t then size n else 0 := by
  by_cases e : s = t
  · subst t; simp [size]
  simp_rw [←χ_diff_left]
  rw [ite_eq_right e]
  exact cancelχ _ (mt symmDiff_eq_empty.mp e)

def series (a : Vertex n → Op d) (x : Vertex n) : Op d := ∑ s, χ s x • a s
def cf (f : Vertex n → Op d) (s : Vertex n) : Op d := (size n)⁻¹ • series f s

theorem series_twice (f : Vertex n → Op d) (x : Vertex n) : series (series f) x = size n • f x := by
  simp only [series,smul_sum,smul_smul]
  rw [sum_comm]
  simp_rw [←sum_smul]
  have e (s : Vertex n) : ∑ t, χ t x * χ s t = if x = s then size n else 0 := by
    simp_rw [χ_symm _ x]
    exact orthogonal x s
  simp_rw [e]
  simp

theorem inversion (f : Vertex n → Op d) (x : Vertex n) : series (cf f) x = f x := by
  have h : series (cf f) x = (size n)⁻¹ • series (series f) x := by
    simp only [series,cf,smul_sum,smul_comm (size n)⁻¹]
  rw [h,series_twice,inv_smul_smul₀ (size_pos n).ne']

@[simp] theorem cf_series (a : Vertex n → Op d) (s : Vertex n) : cf (series a) s = a s := by
  rw [cf,series_twice,inv_smul_smul₀ (size_pos n).ne']

@[simp] theorem cf_zero (s : Vertex n) : cf (fun _ => (0:Op d)) s = 0 := by simp [cf,series]
theorem cf_add (f g : Vertex n → Op d) (s : Vertex n) :
    cf (fun x => f x + g x) s = cf f s + cf g s := by
  simp [cf,series,smul_add,sum_add_distrib]

theorem cf_smul (f : Vertex n → Op d) (s : Vertex n) (r : ℝ) :
    cf (fun x => r • f x) s = r • cf f s := by
  simp only [cf,series,smul_comm r,smul_sum]

theorem cf_χ (f : Vertex n → Op d) (s t : Vertex n) :
    cf (fun x => χ t x • f x) s = cf f (s ∆ t) := by
  unfold cf series
  congr 1
  apply sum_congr rfl
  intro x _
  dsimp only
  rw [χ_diff,χ_symm t x,smul_smul]

theorem cf_mul (f : Vertex n → Op d) (a : Vertex n → Op d) (s z : Vertex n) :
    cf (fun x => f x * series a (x ∆ z)) s =
      ∑ t, χ t z • (cf f (s ∆ t) * a t) := by
  unfold cf series
  simp only [Finset.mul_sum,mul_smul_comm,smul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro t _
  rw [Finset.sum_mul]
  simp only [smul_sum]
  apply sum_congr rfl
  intro x _
  rw [smul_mul_assoc,smul_mul_assoc,χ_diff,χ_diff,χ_symm t x]
  simp only [smul_smul]
  congr 1
  ring

theorem product (f : Vertex n → Op d) (s z : Vertex n) :
    cf (fun x => f x * f (x ∆ z)) s =
      ∑ t, χ t z • (cf f (s ∆ t) * cf f t) := by
  simpa only [inversion] using cf_mul f (cf f) s z

theorem cf_herm {f : Vertex n → Op d} (h : ∀ x,(f x)ᴴ = f x) (s : Vertex n) :
    (cf f s)ᴴ = cf f s := by
  simp [cf,series,Matrix.conjTranspose_sum,h]

end
end OrthoColor
