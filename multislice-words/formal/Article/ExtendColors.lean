import Article.Factor

namespace Multislice
open Finset Equiv
open scoped Classical
noncomputable section
variable {I P : Type} [Fintype P] {K R : Finset I} {μ : P → ℕ} {a : P}

theorem remove_sum (μ : P → ℕ) (a : P) : size (remove μ a) + μ a = size μ := by
  unfold size
  rw [←sum_erase_add univ _ (mem_univ a),←sum_erase_add univ μ (mem_univ a)]
  simp only [remove,Function.update_self,add_zero]
  exact congrArg (· + μ a) (sum_congr rfl fun i hi => Function.update_of_ne (mem_erase.mp hi).1 _ _)

theorem remove_budget (μ : P → ℕ) (a : P) (t : ℕ) :
    budget (remove μ a) t + min t (μ a) = budget μ t := by
  unfold budget
  rw [←sum_erase_add univ _ (mem_univ a),←sum_erase_add univ (fun i => min t (μ i)) (mem_univ a)]
  simp only [remove,Function.update_self,Nat.min_zero,add_zero]
  congr 1
  exact sum_congr rfl fun i hi => by simp [(mem_erase.mp hi).1]

theorem remove_cost (μ : P → ℕ) (a : P) :
    (μ a).factorial * price (remove μ a) = price μ := by
  unfold price
  rw [←mul_prod_erase univ _ (mem_univ a),←mul_prod_erase univ
    (fun i => (μ i).factorial) (mem_univ a)]
  simp only [remove,Function.update_self,Nat.factorial_zero,one_mul]
  congr 1
  exact prod_congr rfl fun i hi => by simp [(mem_erase.mp hi).1]

theorem extend_colors (K : Finset I) (T : Finset ℕ) (c : I → ℕ) :
    ∃ g : I → ℕ, Set.InjOn g K ∧ (∀ i, i∉K → g i=c i) ∧
        min T.card K.card ≤ (K.filter (fun i => g i ∈ T)).card := by
  obtain ⟨Q,hq,k⟩ : ∃ Q : Finset ℕ, Q.card=K.card ∧ min T.card K.card ≤ (Q∩T).card := by
    rcases le_total T.card K.card with t|t
    · obtain ⟨Q,h,e⟩ := Infinite.exists_superset_card_eq T K.card t
      exact ⟨Q,e,by rw [inter_eq_right.mpr h];exact min_le_left _ _⟩
    obtain ⟨Q,h,e⟩ := exists_subset_card_eq t
    exact ⟨Q,e,by rw [inter_eq_left.mpr h,e];exact min_le_right _ _⟩
  let e : K ≃ Q := Fintype.equivOfCardEq (by simpa using hq.symm)
  let g (i) := if h : i∈K then (e ⟨i,h⟩).val else c i
  have inj : Set.InjOn g K := by
    intro i hi j hj t
    simp only [g,dite_eq_left (show i∈K from hi),dite_eq_left (show j∈K from hj)] at t
    exact congrArg Subtype.val (e.injective (Subtype.ext t))
  refine ⟨g,inj,fun i h => dite_eq_right h,k.trans ?_⟩
  apply le_trans _ (card_image_le (f:=g))
  apply card_le_card
  intro u hu
  obtain ⟨h,t⟩ := mem_inter.mp hu
  obtain ⟨⟨i,hi⟩,he⟩ := e.surjective ⟨u,h⟩
  have v : g i=u := by simp [g,hi,he]
  exact mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,by rw [v];exact t⟩,v⟩

theorem lift_forbidden (inc : K⊆R) (eq : K.card = μ a)
    {c : I → ℕ} (h : Forbidden (R \ K) (remove μ a) c) :
    ∃ g, Set.InjOn g K ∧ (∀ i, i∉K → g i=c i) ∧ Forbidden R μ g := by
  obtain ⟨T,t⟩ := h
  obtain ⟨g,inj,m,b⟩ := extend_colors K T c
  refine ⟨g,inj,m,T,?_⟩
  rw [←remove_budget,eq.symm]
  have sub : ((R \ K).filter fun i => c i ∈ T) ∪ K.filter (fun i => g i ∈ T) ⊆
      R.filter (fun i => g i ∈ T) := by
    intro i hi
    rcases mem_union.mp hi with l|l
    · obtain ⟨u,v⟩ := mem_filter.mp l
      obtain ⟨r,n⟩ := mem_sdiff.mp u
      exact mem_filter.mpr ⟨r,by rw [m i n];exact v⟩
    exact filter_subset_filter _ inc l
  have j := card_le_card sub
  rw [card_union_of_disjoint (by simp [disjoint_left];tauto)] at j
  omega

end
end Multislice
