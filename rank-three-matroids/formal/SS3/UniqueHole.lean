import SS3.Model

open Set Journal.Weights

namespace SS3

variable {G : Type*} [AddCommGroup G] [Finite G]

/-- A periodic completion obtained by filling one hole completes the entire
`J`-coset of the hole when it is an `X`-translate of an original full coset. -/
theorem core_insert_single_hole (S : Set G) (X J : AddSubgroup G) (y z : G)
    (hy : y ∉ S) (hx : X ≤ periods (insert y S)) (hz : z ∈ core J S)
    (hd : y - z ∈ X) :
    (core J (insert y S)).ncard = (core J S).ncard + Nat.card J ∧
      Nat.card J ≤ partialMass S J + 1 := by
  let T := (fun j : G => y + j) '' (J : Set G)
  have hy_core : y ∈ core J (insert y S) := by
    intro j hj
    have h := (mem_periods.mp (hx hd) (z + j)).mpr (mem_insert_of_mem y (hz j hj))
    have hshift : z + j + (y - z) = y + j := by
      rw [add_right_comm z j (y - z), add_comm z (y - z), sub_add_cancel]
    rwa [hshift] at h
  have hT_core : T ⊆ core J (insert y S) := by
    rintro _ ⟨j, hj, rfl⟩
    exact (mem_periods.mp (le_periods_core J (insert y S) hj) y).mpr hy_core
  have hT_sub : T ⊆ insert y S := hT_core.trans (core_subset J (insert y S))
  have hdisj : Disjoint (core J S) T := by
    apply Set.disjoint_left.mpr
    rintro a ha ⟨j, hj, rfl⟩
    apply hy
    simpa only [add_assoc, add_neg_cancel, add_zero] using ha (-j) (J.neg_mem hj)
  have hcore_eq : core J (insert y S) = core J S ∪ T := by
    ext a
    constructor
    · intro ha
      by_cases hT : a ∈ T
      · exact Or.inr hT
      · left
        intro j hj
        rcases mem_insert_iff.mp (ha j hj) with he | hs
        · have hpre : y + -j = a := by rw [← he, add_assoc, add_neg_cancel, add_zero]
          exact (hT ⟨-j, J.neg_mem hj, hpre⟩).elim
        · exact hs
    · rintro (ha | ha)
      · exact fun j hj => mem_insert_of_mem y (ha j hj)
      · exact hT_core ha

  have hT_card : T.ncard = Nat.card J := by
    change ((fun j : G => y + j) '' (J : Set G)).ncard = _
    rw [ncard_image_of_injective _ (fun _ _ h => add_left_cancel h)]
    rfl
  refine ⟨?_, ?_⟩
  · rw [hcore_eq, ncard_union_eq hdisj, hT_card]
  · have hsub : T ⊆ insert y (S \ core J S) := by
      intro a ha
      rcases mem_insert_iff.mp (hT_sub ha) with he | hs
      · exact mem_insert_iff.mpr (Or.inl he)
      · exact mem_insert_of_mem y ⟨hs, fun hc => Set.disjoint_left.mp hdisj hc ha⟩
    calc
      Nat.card J = T.ncard := hT_card.symm
      _ ≤ (insert y (S \ core J S)).ncard := ncard_le_ncard hsub
      _ ≤ partialMass S J + 1 := ncard_insert_le y _

end SS3
