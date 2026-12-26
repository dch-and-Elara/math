import SS3.Model

open Set Journal.Weights

namespace SS3

variable {G : Type*} [AddCommGroup G] [Finite G]

/-- Filling the unique partial two-element coset restores the period and completes
one coset of any subgroup whose core contains the original partial point. -/
theorem core_insert_of_unique_partial (S : Set G) (X J : AddSubgroup G)
    (hx : Nat.card X = 2) (z : G) (hz : S \ core X S = {z}) (hj : z ∈ core J S) :
    ∃ y ∉ S, X ≤ periods (insert y S) ∧
      (core J (insert y S)).ncard = (core J S).ncard + Nat.card J ∧
      Nat.card J ≤ partialMass S J + 1 := by
  classical
  obtain ⟨x, hx0, huniq⟩ := (Nat.card_eq_two_iff' (0 : X)).mp hx
  have hx_ne_zero : (x : G) ≠ 0 := fun h => hx0 (Subtype.ext h)
  have hX (a : G) (ha : a ∈ X) : a = 0 ∨ a = (x : G) := by
    by_cases h : a = 0
    · exact Or.inl h
    · have he : (⟨a, ha⟩ : X) = x := huniq ⟨a, ha⟩ (fun he => h (congrArg Subtype.val he))
      exact Or.inr (congrArg Subtype.val he)
  have hx_add : (x : G) + (x : G) = 0 := by
    rcases hX _ (X.add_mem x.property x.property) with h | h
    · exact h
    · exact (hx_ne_zero (add_left_cancel (h.trans (add_zero _).symm))).elim

  have hz_partial : z ∈ S \ core X S := by rw [hz]; exact mem_singleton z
  have hcoreX {a : G} (ha : a ∈ S) (hne : a ≠ z) : a ∈ core X S := by
    by_contra h
    have hp : a ∈ S \ core X S := ⟨ha, h⟩
    rw [hz] at hp
    exact hne (mem_singleton_iff.mp hp)

  let y := z + (x : G)
  have hy : y ∉ S := by
    intro h
    apply hz_partial.2
    intro a ha
    rcases hX a ha with rfl | rfl
    · simpa only [add_zero] using hz_partial.1
    · exact h
  have hstep (a : G) (ha : a ∈ insert y S) : a + (x : G) ∈ insert y S := by
    rcases mem_insert_iff.mp ha with rfl | ha
    · simpa only [y, add_assoc, hx_add, add_zero] using mem_insert_of_mem y hz_partial.1
    · by_cases h : a = z
      · subst a
        exact mem_insert y S
      · exact mem_insert_of_mem y (hcoreX ha h (x : G) x.property)
  have hperiod : X ≤ periods (insert y S) := by
    intro a ha
    apply mem_periods.mpr
    rcases hX a ha with rfl | rfl
    · simp
    · intro b
      refine ⟨fun hb => ?_, hstep b⟩
      simpa only [add_assoc, hx_add, add_zero] using hstep (b + (x : G)) hb

  let T := (fun j : G => y + j) '' (J : Set G)
  have hT_sub : T ⊆ insert y S := by
    rintro _ ⟨j, hJ, rfl⟩
    by_cases h : j = 0
    · simp [h]
    · have hne : z + j ≠ z := fun he => h (add_left_cancel (he.trans (add_zero z).symm))
      have hm := hcoreX (hj j hJ) hne (x : G) x.property
      rw [add_right_comm z j (x : G)] at hm
      exact mem_insert_of_mem y hm
  have hT_core : T ⊆ core J (insert y S) := by
    rintro _ ⟨j, hJ, rfl⟩ k hk
    rw [add_assoc]
    exact hT_sub ⟨j + k, J.add_mem hJ hk, rfl⟩
  have hdisj : Disjoint (core J S) T := by
    apply Set.disjoint_left.mpr
    rintro a ha ⟨j, hJ, rfl⟩
    apply hy
    simpa only [add_assoc, add_neg_cancel, add_zero] using ha (-j) (J.neg_mem hJ)
  have hcore_eq : core J (insert y S) = core J S ∪ T := by
    ext a
    constructor
    · intro ha
      by_cases hT : a ∈ T
      · exact Or.inr hT
      · left
        intro j hJ
        rcases mem_insert_iff.mp (ha j hJ) with he | hs
        · have hpre : y + -j = a := by rw [← he, add_assoc, add_neg_cancel, add_zero]
          exact (hT ⟨-j, J.neg_mem hJ, hpre⟩).elim
        · exact hs
    · rintro (ha | ha)
      · exact fun j hJ => mem_insert_of_mem y (ha j hJ)
      · exact hT_core ha

  have hT_card : T.ncard = Nat.card J := by
    change ((fun j : G => y + j) '' (J : Set G)).ncard = _
    rw [ncard_image_of_injective _ (fun _ _ h => add_left_cancel h)]
    rfl
  refine ⟨y, hy, hperiod, ?_, ?_⟩
  · rw [hcore_eq, ncard_union_eq hdisj, hT_card]
  · have hsub : T ⊆ insert y (S \ core J S) := by
      intro a ha
      rcases mem_insert_iff.mp (hT_sub ha) with rfl | hs
      · exact mem_insert y _
      · exact mem_insert_of_mem y ⟨hs, fun hc => Set.disjoint_left.mp hdisj hc ha⟩
    calc
      Nat.card J = T.ncard := hT_card.symm
      _ ≤ (insert y (S \ core J S)).ncard := ncard_le_ncard hsub
      _ ≤ partialMass S J + 1 := ncard_insert_le y _

end SS3
