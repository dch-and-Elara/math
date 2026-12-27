import Affine.ThreeGroup
import Mathlib.Data.ZMod.Basic
open Finset Matrix
open scoped BigOperators
namespace Affine.FiniteAlphabet.High
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

variable {p m : ℕ} [Fact p.Prime]

def cut (m : ℕ) (x : ZMod p) : ℝ := if x.val < m then 1 else 0
def overlap {K : Type*} [Add K] [Fintype K] (b : K → ℝ) (t : K) :=
  𝔼 x, b x * b (x+t)

lemma cut_mean (h : m ≤ p) : (𝔼 x : ZMod p, cut m x) = (m:ℝ)/p := by
  have hc : (univ.filter (fun x : ZMod p => x.val < m)).card = m := by
    refine Eq.trans ?_ (card_range m)
    apply card_bij (fun x _ => x.val)
    · intro x hx; exact mem_range.mpr (mem_filter.mp hx).2
    · intro x _ y _ hxy; exact ZMod.val_injective p hxy
    intro i hi
    have hh := mem_range.mp hi
    have he := ZMod.val_natCast_of_lt (hh.trans_le h)
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,by rwa [he]⟩,he⟩
  rw [Fintype.expect_eq_sum_div_card, ZMod.card]
  simp [cut,hc]

lemma reflect_cut (h : p = 2*m+1) (x : ZMod p) :
    cut m ((↑(m-1) : ZMod p)-x) = cut m x := by
  have hs (y : ZMod p) (hy : y.val < m) : ((↑(m-1) : ZMod p)-y).val < m := by
    have he : (↑(m-1) : ZMod p)-y = ((↑(m-1-y.val)) : ZMod p) := by
      rw [Nat.cast_sub (by omega : y.val ≤ m-1), ZMod.natCast_zmod_val]
    rw [he, ZMod.val_natCast_of_lt (by omega)]
    omega
  have he : ((↑(m-1) : ZMod p)-x).val < m ↔ x.val < m :=
    ⟨fun hh => by simpa using hs _ hh,hs _⟩
  simp [cut,he]

lemma triangle (h : p = 2*m+1) (t : ZMod p) (ht : t.val ≤ m) :
    overlap (cut m) t = ((m-t.val : ℕ):ℝ)/p := by
  rw [← cut_mean (by omega : m-t.val ≤ p)]
  apply expect_congr rfl
  intro x _
  by_cases hx : x.val < m
  · have he : (x+t).val = x.val + t.val := ZMod.val_add_of_lt (by omega)
    simp [cut,hx,he,show x.val + t.val < m ↔ x.val < m-t.val by omega]
  simp [cut,hx,show ¬ x.val < m-t.val by omega]

lemma overlap_neg {K : Type*} [AddCommGroup K] [Fintype K] (b : K → ℝ) (t : K) :
    overlap b (-t) = overlap b t := by
  apply Fintype.expect_equiv (Equiv.addRight (-t))
  intro x
  simp [mul_comm]

lemma sum_triangle (h : p = 2*m+1) :
    ∑ x : ZMod p, (((m-x.val : ℕ):ℝ))^2 = (m:ℝ)*(m+1)*(2*m+1)/6 := by
  have hs (n : ℕ) : ∑ i ∈ range n, ((i:ℝ)+1)^2 = (n:ℝ)*(n+1)*(2*n+1)/6 := by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ,ih]; push_cast; ring
  rw [← hs]
  let S := univ.filter fun x : ZMod p => x.val < m
  rw [← sum_subset (subset_univ S) (fun x _ hx => by
    have he : m ≤ x.val := by simpa [S] using hx
    simp [Nat.sub_eq_zero_of_le he])]
  apply sum_bij (fun x _ => m-1-x.val)
  · intro x hx
    have := (mem_filter.mp hx).2
    exact mem_range.mpr (by omega)
  · intro x hx y hy he
    have := (mem_filter.mp hx).2
    have := (mem_filter.mp hy).2
    apply ZMod.val_injective p
    omega
  · intro i hi
    have := mem_range.mp hi
    have he : ((↑(m-1-i) : ZMod p)).val = m-1-i := ZMod.val_natCast_of_lt (by omega)
    exact ⟨↑(m-1-i),mem_filter.mpr ⟨mem_univ _,by rw [he]; omega⟩,by rw [he]; omega⟩
  · intro x hx
    have := (mem_filter.mp hx).2
    rw [show m-x.val = m-1-x.val+1 by omega]
    push_cast
    rfl

theorem triangle_square (h : p = 2*m+1) :
    (𝔼 t : ZMod p, (overlap (cut m) t)^2) = (2*(m:ℝ)^3+m)/(3*p^3) := by
  let w (t : ZMod p) := ((m-t.val : ℕ):ℝ)^2
  have hp : (p:ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have eq (t : ZMod p) :
      (overlap (cut m) t)^2 =
        (w t + w (-t) - (if t=0 then (m:ℝ)^2 else 0))/(p:ℝ)^2 := by
    by_cases ht : t=0
    · subst t
      rw [triangle h _ (by simp)]
      simp [w,div_pow]
    let _ : NeZero t := ⟨ht⟩
    have he := ZMod.val_neg_of_ne_zero t
    have hl := t.val_lt
    by_cases hh : t.val ≤ m
    · have hz : w (-t) = 0 := by simp [w,Nat.sub_eq_zero_of_le (by omega : m ≤ (-t).val)]
      rw [triangle h _ hh]
      rw [hz]; simp [w,ht,div_pow]
    have hz : w t = 0 := by simp [w,Nat.sub_eq_zero_of_le (by omega : m ≤ t.val)]
    rw [← overlap_neg,triangle h _ (by omega)]
    rw [hz]; simp [w,ht,div_pow]
  have hw : ∑ t, w t = (m:ℝ)*(m+1)*(2*m+1)/6 := sum_triangle h
  have hu : ∑ t, w (-t) = ∑ t, w t := Fintype.sum_equiv (Equiv.neg _) _ _ (fun _ => rfl)
  simp_rw [eq,Fintype.expect_eq_sum_div_card,← sum_div,sum_sub_distrib,sum_add_distrib,
    hu,hw,ZMod.card]
  simp only [sum_ite_eq',mem_univ,ite_true]
  field_simp
  ring

#print axioms triangle_square
end
end Affine.FiniteAlphabet.High
