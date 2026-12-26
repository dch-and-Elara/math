import SS3.Model
import SS3.Count

open Set Journal.Weights

namespace SS3

variable {G : Type*} [AddCommGroup G]

theorem core_antitone (S : Set G) {H K : AddSubgroup G} (h : H ≤ K) :
    core K S ⊆ core H S := by
  intro _ hg k hk
  exact hg k (h hk)

/-- Translation periods of a set are also periods of its core. -/
theorem core_preserves_periods (H K : AddSubgroup G) (S : Set G) (h : H ≤ periods S) :
    H ≤ periods (core K S) := by
  intro t ht
  apply mem_periods.mpr
  intro g
  change (∀ k ∈ K, g + t + k ∈ S) ↔ ∀ k ∈ K, g + k ∈ S
  simp only [add_right_comm g t, mem_periods.mp (h ht)]

/-- Taking the two cores successively gives the core for the subgroup they generate. -/
theorem core_sup_eq (H K : AddSubgroup G) (S : Set G) :
    core (H ⊔ K) S = core H (core K S) := by
  apply Set.Subset.antisymm
  · exact subset_core (core_antitone S (show K ≤ H ⊔ K from le_sup_right))
      (le_sup_left.trans (le_periods_core (H ⊔ K) S))
  · exact subset_core ((core_subset H (core K S)).trans (core_subset K S))
      (sup_le (le_periods_core H (core K S))
        (core_preserves_periods K H (core K S) (le_periods_core K S)))

/-- An aperiodic set has a point outside its core for every nontrivial subgroup. -/
theorem partialMass_pos [Finite G] (S : Set G) (H : AddSubgroup G)
    (ha : Aperiodic S) (h : 1 < Nat.card H) : 0 < partialMass S H := by
  classical
  rw [partialMass, Set.ncard_pos (Set.toFinite _)]
  by_contra hEmpty
  have hSub : S ⊆ core H S := by
    intro z hz
    by_contra hz'
    exact hEmpty ⟨z, hz, hz'⟩
  have hEq : core H S = S := (core_subset H S).antisymm hSub
  have hPeriods : H ≤ periods S := hEq ▸ le_periods_core H S
  let : Subsingleton H :=
    ⟨fun a b => Subtype.ext
      ((ha a (hPeriods a.property)).trans (ha b (hPeriods b.property)).symm)⟩
  exact (ne_of_gt h) (Nat.card_of_subsingleton (0 : H))

theorem partialMass_eq_one_iff (S : Set G) (H : AddSubgroup G) :
    partialMass S H = 1 ↔ ∃ z, S \ core H S = {z} :=
  Set.ncard_eq_one

end SS3
