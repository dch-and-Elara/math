import Article.Isolate

namespace Multislice
open Finset
open scoped Classical
noncomputable section
variable {P : Type} [Fintype P]

def shorten (μ : P → ℕ) (a : P) := Function.update μ a (μ a - 1)
def remove (μ : P → ℕ) (a : P) := Function.update μ a 0
def topSet (μ : P → ℕ) (a : P) := univ.filter (fun b => μ b = μ a)

variable {μ : P → ℕ} {a : P}

theorem budget_all (μ : P → ℕ) (h : ℕ) (he : ∀ b, μ b ≤ h) :
    budget μ h = size μ := by simp [budget,size,fun b => min_eq_right (he b)]

theorem budget_short (μ : P → ℕ) (a : P) {j : ℕ} (l : j < μ a) :
    budget (shorten μ a) j = budget μ j := by
  apply sum_congr rfl
  intro i _
  by_cases e : i=a
  · subst i
    rw [shorten,Function.update_self,min_eq_left (by omega),min_eq_left l.le]
  simp [shorten,e]

omit [Fintype P] in
theorem lower (μ : P → ℕ) (a b : P) : shorten μ a b ≤ μ b := by
  by_cases e : b=a <;> simp [shorten,e]

theorem length_short (pos : 0 < μ a) : size (shorten μ a) + 1 = size μ := by
  unfold size
  rw [← add_sum_erase _ _ (mem_univ a),←add_sum_erase _ μ (mem_univ a)]
  have eq : ∑ b ∈ univ.erase a, shorten μ a b = ∑ b ∈ univ.erase a, μ b :=
    sum_congr rfl fun b hb => Function.update_of_ne (mem_erase.mp hb).1 _ _
  rw [eq,shorten,Function.update_self];omega

theorem cost_short (pos : 0 < μ a) : price μ = μ a * price (shorten μ a) := by
  unfold price
  rw [←mul_prod_erase _ _ (mem_univ a),←mul_prod_erase univ
    (fun b => (shorten μ a b).factorial) (mem_univ a)]
  have eq : ∏ b ∈ univ.erase a, (shorten μ a b).factorial = ∏ b ∈ univ.erase a, (μ b).factorial :=
    prod_congr rfl fun b hb => by simp [shorten,(mem_erase.mp hb).1]
  rw [eq,shorten,Function.update_self,←mul_assoc]
  congr 1
  exact (by simpa [Nat.sub_add_cancel pos] using Nat.factorial_succ (μ a-1))

theorem cost_pos (μ : P → ℕ) : 0 < price μ := prod_pos fun _ _ => Nat.factorial_pos _

theorem top_exists (n : 0 < size μ) : ∃ a, Tall μ a ∧ 0 < μ a := by
  have u : (univ : Finset P).Nonempty := by
    by_contra! h
    simp [size,h] at n
  obtain ⟨a,_,ha⟩ := exists_max_image univ μ u
  refine ⟨a,fun b => ha b (mem_univ _),?_⟩
  by_contra! z
  have e : μ = 0 := funext fun b => Nat.eq_zero_of_le_zero ((ha b (mem_univ _)).trans z)
  simp [e,size] at n

theorem budget_top (ma : Tall μ a) (pos : 0 < μ a) :
    budget μ (μ a - 1) + (topSet μ a).card = size μ := by
  have e (b) : min (μ a-1) (μ b) + (if μ b=μ a then 1 else 0) = μ b := by
    have l := ma b
    split <;> omega
  have h := sum_congr (s₁:=univ) rfl (fun i _ => e i)
  rw [sum_add_distrib,sum_boole,Nat.cast_id] at h
  exact h

theorem top_pos (μ : P → ℕ) (a) : 0 < (topSet μ a).card :=
  card_pos.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩

end
end Multislice
