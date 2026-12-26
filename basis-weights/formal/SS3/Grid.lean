import SS3.OnePartial
import SS3.Inside
import SS3.Gap

/-! Two distinct missing columns of a periodic completion. -/
open Set Journal.Weights
namespace SS3
variable {G : Type*} [AddCommGroup G] [Finite G] {X J : AddSubgroup G}
variable {S T : Set G} {y z : G}

omit [Finite G] in
theorem orbit_subset_of_periods (h : J ≤ periods T) (hz : z ∈ T) :
    orbit J z ⊆ T :=
  mem_core_iff_orbit_subset.mp (subset_core Subset.rfl h hz)

theorem core_gain_two (hst : S ⊆ T) (hy : y ∈ core J T) (hz : z ∈ core J T)
    (hny : y ∉ S) (hnz : z ∉ S) (hd : y - z ∉ J) :
    (core J S).ncard + 2 * Nat.card J ≤ (core J T).ncard := by
  have hn (a : G) (ha : a ∉ S) : Disjoint (core J S) (orbit J a) := by
    refine disjoint_left.mpr fun b hb hba => ha ?_
    apply mem_core_iff_orbit_subset.mp hb
    rw [orbit_eq_of_mem hba]
    exact mem_orbit_self J a
  have ho : Disjoint (orbit J y) (orbit J z) := by
    refine disjoint_left.mpr fun b hby hbz => hd ?_
    change y ∈ orbit J z
    rw [← orbit_eq_of_mem hbz, orbit_eq_of_mem hby]
    exact mem_orbit_self J y
  have hsub : core J S ∪ (orbit J y ∪ orbit J z) ⊆ core J T :=
    union_subset (fun _ h j hj => hst (h j hj))
      (union_subset (orbit_subset_of_periods (le_periods_core J T) hy)
        (orbit_subset_of_periods (le_periods_core J T) hz))
  have h := ncard_le_ncard hsub
  rwa [ncard_union_eq (disjoint_union_right.mpr ⟨hn y hny,hn z hnz⟩),
    ncard_union_eq ho, ncard_orbit, ncard_orbit, ← two_mul] at h

/-- A full column crossing a partial row occupies at least one intersection coset. -/
theorem crossing_lower (hz : z ∈ core J S) (hp : z ∉ core X S) :
    Nat.card (X ⊓ J : AddSubgroup G) ≤ partialMass S X := by
  rw [← ncard_orbit _ z]
  refine ncard_le_ncard ?_
  intro a ha
  have hx : a ∈ orbit X z := ha.1
  refine ⟨mem_core_iff_orbit_subset.mp hz (show a ∈ orbit J z from ha.2),fun h => hp ?_⟩
  apply mem_core_iff_orbit_subset.mpr
  rw [← orbit_eq_of_mem hx]
  exact mem_core_iff_orbit_subset.mp h

omit [Finite G] in
/-- All holes in this row lie in the new full columns of the completion. -/
theorem row_in_completed_core (hst : S ⊆ T) (ht : X ≤ periods T) (hz : z ∈ core J S) :
    orbit X z ⊆ core J T :=
  orbit_subset_of_periods (core_preserves_periods X J T ht) (fun j hj => hst (hz j hj))

end SS3
