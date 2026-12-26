import SS3.OrbitMass
import SS3.Gap

open Set Journal.Weights

namespace SS3

variable {G : Type*} [AddCommGroup G]

/-- Filling the unique partial coset adds one full coset to the original core. -/
theorem one_completion [Finite G] {S : Set G} {X : AddSubgroup G}
    (h : (partRows S X).ncard = 1) :
    ∃ T : Set G, S ⊆ T ∧ X ≤ periods T ∧ T.ncard = (core X S).ncard + Nat.card X ∧
      ∀ z ∈ S \ core X S, T \ S ⊆ orbit X z := by
  obtain ⟨z, hz, hAll⟩ := exists_partial_orbit_of_partRows_ncard_eq_one S X h
  refine ⟨S ∪ (orbit X z \ S), subset_union_left,
    le_periods_union_orbit_sdiff S X z hAll, ?_, ?_⟩
  · have hRow := partialMass_add_ncard_orbit_sdiff S X z hAll hz.2
    have hCore := partial_add_core X S
    rw [Set.ncard_union_eq disjoint_sdiff_right]
    omega
  · intro w hw a ha
    have haOrbit : a ∈ orbit X z := (ha.1.resolve_left ha.2).1
    rw [orbit_eq_of_mem (hAll hw)]
    exact haOrbit

/-- Any two distinct holes of the completion lie in the same coset of `X`. -/
theorem one_completion_holes {S T : Set G} {X : AddSubgroup G}
    (h : (partRows S X).ncard = 1)
    (hrow : ∀ z ∈ S \ core X S, T \ S ⊆ orbit X z)
    (hh : 2 ≤ (T \ S).ncard) :
    ∃ a ∈ T \ S, ∃ b ∈ T \ S, a ≠ b ∧ a - b ∈ X := by
  obtain ⟨z, hz, _⟩ := exists_partial_orbit_of_partRows_ncard_eq_one S X h
  obtain ⟨⟨a, ha, b, hb, hab⟩, _⟩ := Set.one_lt_ncard_iff_nontrivial_and_finite.mp hh
  have hSame : a ∈ orbit X b := by
    rw [orbit_eq_of_mem (hrow z hz hb)]
    exact hrow z hz ha
  exact ⟨a, ha, b, hb, hab, mem_orbit.mp hSame⟩

end SS3
