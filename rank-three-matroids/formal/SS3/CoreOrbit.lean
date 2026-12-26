import SS3.Inside
import SS3.OnePartial

open Set Journal.Weights

namespace SS3

variable {G : Type*} [AddCommGroup G]


/-- The other `L`-cosets in the join orbit account for a gap between the two cores.
The named hypothesis `_hz` records the crossing point in the interface. -/
theorem orbit_gap_core [Finite G] {J L : AddSubgroup G} {S : Set G} {z : G}
    (_hz : z ∈ core J S) (hn : z ∉ core L S)
    (h : ∀ j ∈ J, j ∉ L → z + j ∈ core L S) :
    (core (J ⊔ L) S).ncard + Nat.card (J ⊔ L : AddSubgroup G) ≤
      (core L S).ncard + Nat.card L := by
  have hDiff : orbit (J ⊔ L) z \ orbit L z ⊆ core L S \ core (J ⊔ L) S := by
    intro a ha
    obtain ⟨j, hj, l, hl, hjl⟩ := AddSubgroup.mem_sup.mp (mem_orbit.mp ha.1)
    have hjL : j ∉ L := fun hjL => ha.2 (mem_orbit.mpr (hjl ▸ L.add_mem hjL hl))
    have haEq : z + j + l = a := by rw [add_assoc, hjl, add_sub_cancel]
    refine ⟨?_, ?_⟩
    · rw [← haEq]
      exact (mem_periods.mp (le_periods_core L S hl) (z + j)).mpr (h j hj hjL)
    · intro haCore
      apply hn
      have hzCore : z ∈ core (J ⊔ L) S := by
        apply mem_core_iff_orbit_subset.mpr
        rw [← orbit_eq_of_mem ha.1]
        exact mem_core_iff_orbit_subset.mp haCore
      exact core_antitone S le_sup_right hzCore
  have hOrbit : orbit L z ⊆ orbit (J ⊔ L) z :=
    fun _ ha => mem_orbit.mpr (AddSubgroup.mem_sup_right (mem_orbit.mp ha))
  have hCard := ncard_le_ncard hDiff
  have hOrbits := ncard_sdiff_add_ncard_of_subset hOrbit
  have hCores := ncard_sdiff_add_ncard_of_subset
    (core_antitone S (show L ≤ J ⊔ L from le_sup_right))
  rw [ncard_orbit, ncard_orbit] at hOrbits
  omega

/-- A point in the `J`-core outside the join core can be shifted out of the `L`-core. -/
theorem core_crossing_shift {J L : AddSubgroup G} {S : Set G} {g : G}
    (hg : g ∈ core J S \ core (J ⊔ L) S) :
    ∃ z ∈ orbit J g, z ∈ core J S ∧ z ∉ core L S := by
  have hNot : ¬ orbit J g ⊆ core L S := by
    intro hSub
    apply hg.2
    rw [core_sup_eq]
    exact mem_core_iff_orbit_subset.mpr hSub
  obtain ⟨z, hz, hzL⟩ := Set.not_subset.mp hNot
  have hzShift := (mem_periods.mp (le_periods_core J S (mem_orbit.mp hz)) g).mpr hg.1
  exact ⟨z, hz, by simpa only [add_sub_cancel] using hzShift, hzL⟩

end SS3
