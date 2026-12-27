import Affine.Counterexample
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

open Finset Matrix
open scoped BigOperators
namespace Affine.Band
noncomputable section
set_option linter.unusedSectionVars false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def sites (u : Cube ι) := univ.filter fun i => u i ≠ 0
def wt (u : Cube ι) := (sites u).card

@[simp] lemma mem_sites {u : Cube ι} {i : ι} : i ∈ sites u ↔ u i ≠ 0 := by simp [sites]
@[simp] lemma wt_zero : wt (0 : Cube ι) = 0 := by simp [wt, sites]
@[simp] lemma self_add (x : Cube ι) : x+x = 0 := by ext; simp
lemma add_zero_iff (u v : Cube ι) : u+v = 0 ↔ u = v := by
  constructor
  · intro h
    simpa [add_assoc] using congrArg (· + v) h
  · rintro rfl; exact self_add _

lemma wt_add (u v : Cube ι) : wt (u+v) ≤ wt u + wt v := by
  apply le_trans _ (card_union_le (sites u) (sites v))
  apply card_le_card
  intro i
  simp only [mem_sites, mem_union, Pi.add_apply]
  contrapose!
  simp_all

lemma wt_le (u : Cube ι) : wt u ≤ Fintype.card ι := card_le_univ _

def eps (a : Bit) : ℝ := -sign a
def ch (u x : Cube ι) : ℝ := eps (u ⬝ᵥ x)
def ft (f : Cube ι → ℝ) (u : Cube ι) := 𝔼 x, f x * ch u x
def DegreeLE (f : Cube ι → ℝ) (k : ℕ) := ∀ u, ft f u ≠ 0 → wt u ≤ k
def Uses (f : Cube ι → ℝ) (J : Finset ι) := ∀ x y, (∀ i ∈ J, x i = y i) → f x = f y

@[simp] lemma eps_zero : eps 0 = 1 := by simp [eps]
@[simp] lemma eps_one : eps 1 = -1 := by simp [eps]
lemma eps_ne (a : Bit) : eps a ≠ 0 := by rcases bit_cases a with rfl|rfl <;> simp
lemma eps_add (a b : Bit) : eps (a+b) = eps a * eps b := by simp [eps, sign_bit_add]
lemma ch_ne (u x : Cube ι) : ch u x ≠ 0 := eps_ne _
@[simp] lemma ch_zero (x : Cube ι) : ch 0 x = 1 := by simp [ch]
lemma ch_add (u v x : Cube ι) : ch (u+v) x = ch u x * ch v x := by
  simp only [ch, add_dotProduct, eps_add]
lemma ch_add_right (u x y : Cube ι) : ch u (x+y) = ch u x * ch u y := by
  simp only [ch, dotProduct_add, eps_add]
lemma ch_symm (u x : Cube ι) : ch u x = ch x u := by rw [ch, dotProduct_comm, ch]
@[simp] lemma ch_axis (u : Cube ι) (i : ι) : ch u (axis i) = eps (u i) := by
  simp [ch, axis, dotProduct, Pi.single_apply]
@[simp] lemma ch_sq (u x : Cube ι) : ch u x * ch u x = 1 := by rw [← ch_add]; simp

lemma ch_mean (u : Cube ι) : (𝔼 x, ch u x) = if u = 0 then 1 else 0 := by
  split
  · rename_i h; simp [h]
  · rename_i h
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    have hu := (bit_cases (u i)).resolve_left hi
    have hh := Fintype.expect_equiv (Equiv.addRight (axis i)) (fun x => ch u (x+axis i))
      (ch u) (fun _ => rfl)
    simp only [ch_add_right, ch_axis, hu, eps_one, mul_neg_one, expect_neg_distrib] at hh
    linarith

lemma ft_ch (u v : Cube ι) : ft (ch u) v = if u = v then 1 else 0 := by
  simp only [ft, ← ch_add, ch_mean, add_zero_iff]

lemma expansion (f : Cube ι → ℝ) (x : Cube ι) : f x = ∑ u, ft f u * ch u x := by
  unfold ft
  simp_rw [expect_mul, mul_assoc, ← ch_add_right, ← expect_sum_comm]
  have hs (y : Cube ι) : ∑ u, ch u (y+x) =
      (Fintype.card (Cube ι) : ℝ) * (if y=x then 1 else 0) := by
    simp_rw [ch_symm _ (y+x)]
    have h := ch_mean (y+x)
    simp only [add_zero_iff, Fintype.expect_eq_sum_div_card] at h
    rw [← h]
    field_simp
  simp_rw [← mul_sum, hs]
  rw [Fintype.expect_eq_sum_div_card, sum_eq_single x]
  · simp
  · intro y _ h; simp [h]
  · simp

lemma ft_synthesis {A : Type*} [Fintype A] (w : A → ℝ) (s : A → Cube ι) (v : Cube ι) :
    ft (fun x => ∑ a, w a * ch (s a) x) v = ∑ a, if s a = v then w a else 0 := by
  simp only [ft, sum_mul, mul_assoc, expect_sum_comm, ← mul_expect]
  apply sum_congr rfl
  intro a _
  change w a * ft (ch (s a)) v = _
  rw [ft_ch]; split <;> simp

lemma ch_eq_walsh (u x : Cube ι) :
    ch u x = (-1:ℝ)^(wt u) * walsh (sites u) x := by
  have he (S : Finset ι) : eps (∑ i ∈ S, u i*x i) = ∏ i ∈ S, eps (u i*x i) := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert i S hi ih => rw [sum_insert hi, prod_insert hi, eps_add, ih]
  rw [ch, dotProduct, he, wt, walsh, ← prod_const, ← prod_mul_distrib]
  symm
  unfold sites
  rw [prod_filter]
  apply prod_congr rfl
  intro i _
  rcases bit_cases (u i) with h|h <;> simp [h, eps]

lemma ft_walsh (f : Cube ι → ℝ) (u : Cube ι) :
    ft f u = (-1:ℝ)^wt u * walshCoeff f (sites u) := by
  simp only [ft, walshCoeff, ch_eq_walsh, mul_left_comm (f _) _, mul_expect]

theorem degree_iff (f : Cube ι → ℝ) (k : ℕ) :
    DegreeLE f k ↔ ∀ S, walshCoeff f S ≠ 0 → S.card ≤ k := by
  constructor
  · intro hf S h
    let u : Cube ι := fun i => if i ∈ S then 1 else 0
    have hu : sites u = S := by ext; simp [u]
    have hn : ft f u ≠ 0 := by rw [ft_walsh, hu]; exact mul_ne_zero (by simp) h
    simpa only [wt, hu] using hf u hn
  · intro h u hu
    rw [ft_walsh] at hu
    exact h _ (right_ne_zero_of_mul hu)

end
end Affine.Band
