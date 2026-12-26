import SS3.OrbitMass

open Set

namespace SS3

variable {G : Type*} [AddCommGroup G] [Finite G]

/-- Equality of the row count and the partial mass makes each partial row a singleton. -/
theorem inter_orbit_eq_singleton_of_partRows_ncard_eq (S : Set G) (X : AddSubgroup G)
    (h : (partRows S X).ncard = partialMass S X) {z : G} (hz : z ∈ S \ core X S) :
    S ∩ orbit X z = {z} := by
  apply Set.Subset.antisymm
  · intro y hy
    have hyPart : y ∈ S \ core X S := by
      refine ⟨hy.1, fun hyCore => hz.2 (mem_core_iff_orbit_subset.2 ?_)⟩
      rw [← orbit_eq_of_mem hy.2]
      exact mem_core_iff_orbit_subset.1 hyCore
    exact Set.mem_singleton_iff.2 (eq_of_same_partRow S X h hz hyPart (mem_orbit.1 hy.2)).symm
  · exact Set.singleton_subset_iff.2 ⟨hz.1, mem_orbit_self X z⟩

/-- Two or three partial points in at least two rows are either all singleton rows
or a two-point row together with a singleton row. -/
theorem two_or_three_partial_cases (S : Set G) (X : AddSubgroup G)
    (hs : partialMass S X = 2 ∨ partialMass S X = 3) (hrows : 2 ≤ (partRows S X).ncard) :
    ((partRows S X).ncard = partialMass S X ∧ ∀ z ∈ S \ core X S, S ∩ orbit X z = {z}) ∨
      (partialMass S X = 3 ∧ (partRows S X).ncard = 2 ∧
        ∃ a b c : G, a ≠ b ∧ b - a ∈ X ∧ c - a ∉ X ∧ S \ core X S = {a, b, c}) := by
  classical
  by_cases heq : (partRows S X).ncard = partialMass S X
  · exact Or.inl ⟨heq, fun _ hz => inter_orbit_eq_singleton_of_partRows_ncard_eq S X heq hz⟩
  · have hle := partRows_ncard_le_partialMass S X
    have hmass : partialMass S X = 3 := by omega
    have hcount : (partRows S X).ncard = 2 := by omega
    let P := S \ core X S
    let q := QuotientAddGroup.mk' X
    have hpair : ∃ a ∈ P, ∃ b ∈ P, q a = q b ∧ a ≠ b := by
      by_contra! h
      have hinj : Set.InjOn q P := fun _ ha _ hb hab => h _ ha _ hb hab
      exact heq hinj.ncard_image
    obtain ⟨a, ha, b, hb, habq, hab⟩ := hpair
    have hother : ∃ c ∈ P, q c ≠ q a := by
      by_contra! h
      have hsub : partRows S X ⊆ {q a} := by
        rintro _ ⟨c, hc, rfl⟩
        exact Set.mem_singleton_iff.2 (h c hc)
      have hleOne : (partRows S X).ncard ≤ 1 := by
        simpa only [Set.ncard_singleton] using Set.ncard_le_ncard hsub
      omega
    obtain ⟨c, hc, hcq⟩ := hother
    have hac : a ≠ c := fun h => hcq (congrArg q h.symm)
    have hbc : b ≠ c := fun h => hcq ((congrArg q h.symm).trans habq.symm)
    have htriple : P = {a, b, c} := by
      have hsub : ({a, b, c} : Set G) ⊆ P :=
        Set.insert_subset ha (Set.insert_subset hb (Set.singleton_subset_iff.2 hc))
      have hcard : ({a, b, c} : Set G).ncard = 3 :=
        Set.ncard_eq_three.2 ⟨a, b, c, hab, hac, hbc, rfl⟩
      exact (Set.eq_of_subset_of_ncard_le hsub (hmass.trans hcard.symm).le).symm
    refine Or.inr ⟨hmass, hcount, a, b, c, hab, ?_, ?_, htriple⟩
    · exact mem_orbit.1 (mem_orbit_iff_quotient_eq.2 habq.symm)
    · exact fun hca => hcq (mem_orbit_iff_quotient_eq.1 (mem_orbit.2 hca))

end SS3
