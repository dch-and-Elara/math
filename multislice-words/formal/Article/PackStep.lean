import Article.Distance

/-! A constructive form of the capacitated placement criterion.
Take all copies of a letter at once and use the largest residual blocks. -/
namespace Multislice
open Finset
open scoped Classical
noncomputable section

variable {P : Type} [Fintype P] (μ : P → ℕ)
def above (j : ℕ) := univ.filter fun p => j < μ p
def dec (K : Finset P) (p : P) := if p ∈ K then μ p-1 else μ p

structure Largest (K : Finset P) : Prop where
  pos : ∀ a ∈ K, 0 < μ a
  order : ∀ a ∈ K, ∀ b, b ∉ K → μ b ≤ μ a

theorem rise (j : ℕ) : budget μ (j+1) = budget μ j + (above μ j).card := by
  have e (p) : min (j+1) (μ p) = min j (μ p) + (if j<μ p then 1 else 0) := by
    split <;> omega
  unfold budget above
  simp_rw [e]
  rw [sum_add_distrib,sum_boole,Nat.cast_id]

theorem largest {n : ℕ} (h : n ≤ budget μ 1) :
    ∃ K : Finset P, K.card = n ∧ Largest μ K := by
  have e : budget μ 0 = 0 := by simp [budget]
  have u := rise μ 0
  simp only [e,zero_add] at u
  have l : n ≤ (above μ 0).card := h.trans u.le
  obtain ⟨K,hK,v⟩ := exists_max_image ((above μ 0).powersetCard n)
    (fun T => ∑ p ∈ T, μ p) (powersetCard_nonempty.mpr l)
  obtain ⟨s,c⟩ := mem_powersetCard.mp hK
  refine ⟨K,c,fun a ha => (mem_filter.mp (s ha)).2,?_⟩
  intro a ha b hb
  by_contra! g
  have pb : b ∈ above μ 0 := mem_filter.mpr ⟨mem_univ _,by omega⟩
  have m : b ∉ K.erase a := fun t => hb (mem_erase.mp t).2
  have k := v (insert b (K.erase a)) (mem_powersetCard.mpr ⟨insert_subset pb
    ((erase_subset _ _).trans s),by
      have z := card_pos.mpr (show K.Nonempty from ⟨a,ha⟩)
      rw [card_insert_of_notMem m,card_erase_of_mem ha];omega⟩)
  rw [sum_insert m,←add_sum_erase K μ ha] at k
  omega

variable {μ} {K : Finset P}
theorem sum_dec (g : Largest μ K) :
    size (dec μ K) + K.card = size μ := by
  have e (i) : dec μ K i + (if i∈K then 1 else 0) = μ i := by
    unfold dec;split
    next h => have := g.pos _ h;omega
    omega
  have k := sum_congr (s₁:=univ) rfl (fun i _ => e i)
  rw [sum_add_distrib,sum_boole,Nat.cast_id,filter_mem_eq_inter,univ_inter] at k
  exact k

theorem cap_dec (g : Largest μ K) (j : ℕ) :
    budget (dec μ K) j + (K \ above μ j).card = budget μ j := by
  have e (i) : min j (dec μ K i) + (if i∈K \ above μ j then 1 else 0) = min j (μ i) := by
    simp only [dec,mem_sdiff,above,mem_filter,mem_univ,true_and]
    by_cases h : i∈K
    · have := g.pos _ h
      by_cases t : j < μ i <;> simp only [h,t,true_and,ite_true,ite_false,not_true_eq_false,not_false_eq_true] <;> omega
    simp [h]
  have k := sum_congr (s₁:=univ) rfl (fun i _ => e i)
  rw [sum_add_distrib,sum_boole,Nat.cast_id,filter_mem_eq_inter,univ_inter] at k
  exact k

theorem feasible_dec (g : Largest μ K) {j n : ℕ} (h : n ≤ budget μ j)
    (e : n + K.card ≤ budget μ (j+1)) : n ≤ budget (dec μ K) j := by
  have a := cap_dec g j
  by_cases inc : K ⊆ above μ j
  · rw [sdiff_eq_empty_iff_subset.mpr inc,card_empty,add_zero] at a
    exact h.trans a.ge
  obtain ⟨x,hx,hx'⟩ := not_subset.mp inc
  have le : above μ j ⊆ K := by
    intro y hy
    by_contra ne
    exact hx' (mem_filter.mpr ⟨mem_univ _,((mem_filter.mp hy).2.trans_le (g.order _ hx _ ne))⟩)
  rw [rise] at e
  rw [card_sdiff_of_subset le] at a
  omega

end
end Multislice
