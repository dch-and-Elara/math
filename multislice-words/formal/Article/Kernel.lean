import Article.Inversion

namespace Multislice
open Finset
open scoped Classical symmDiff
noncomputable section
set_option maxHeartbeats 920000

variable {I : Type} {J : Finset (Finset I)} {K : Finset I}

theorem null_mask (n : J.card < K.card) :
    ∃ v⊆K, v≠∅ ∧ ∀ A∈J, bit A v=0 := by
  let F := fun z => J.filter (hit z)
  have s : K.powerset.image F ⊆ J.powerset := by
    intro t e;obtain ⟨z,_,rfl⟩ := mem_image.mp e
    exact mem_powerset.mpr (filter_subset _ _)
  have l : (K.powerset.image F).card < K.powerset.card := by
    apply (card_le_card s).trans_lt
    rw [card_powerset,card_powerset]
    exact Nat.pow_lt_pow_right (by decide) n
  obtain ⟨z,hz,u,hu,ne,e⟩ := exists_ne_map_eq_of_card_image_lt l
  refine ⟨z ∆ u,stays_in (mem_powerset.mp hz) (mem_powerset.mp hu),mt symmDiff_eq_empty.mp ne,?_⟩
  intro a ha
  have h : hit z a ↔ hit u a := by
    have t : a∈F z ↔ a∈F u := by rw [e]
    simpa only [F,mem_filter,ha,true_and] using t
  unfold hit bit at h
  rw [bit_add]
  unfold bit;omega

theorem missing_bit (n : J.card < K.card) (s : ∀ A∈J, A.card ≤ 1) :
    ∃ p∈K, ∀ A∈J, bit A {p}=0 := by
  have l : (J.biUnion id).card ≤ J.card := by
    apply card_biUnion_le.trans
    simpa using sum_le_sum s
  obtain ⟨p,hp,m⟩ := not_subset.mp
    (show ¬ K ⊆ J.biUnion id from fun e => n.not_ge ((card_le_card e).trans l))
  refine ⟨p,hp,fun A h => ?_⟩
  have z : p∉A := fun b => m (mem_biUnion.mpr ⟨A,h,b⟩)
  simp [bit,z]

variable {M : Type} [AddCommGroup M]

theorem lower_zero (n : J.card < K.card) (g : M)
    (h : g+g≠0 → ∀ A∈J, A.card ≤ 1) :
    ∑ z∈K.powerset with (∀ A∈J, hit z A), ((-1:ℤ)^z.card) • g = 0 := by
  by_cases t : g+g=0
  · obtain ⟨v,l,m,u⟩ := null_mask n
    exact van_small v l m u g (.inr t)
  obtain ⟨p,hp,v⟩ := missing_bit n (h t)
  exact van_small {p} (singleton_subset_iff.mpr hp) (by simp) v g (.inl (by simp))


end
end Multislice
