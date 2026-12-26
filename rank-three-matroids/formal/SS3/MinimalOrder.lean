import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Data.SetLike.Fintype
import Mathlib.Order.Preorder.Finite

namespace SS3

variable {G : Type*} [AddGroup G] [Finite G]

/-- A subgroup satisfying `p` contains an inclusion-minimal subgroup satisfying `p`. -/
theorem exists_minimal_subgroup (p : AddSubgroup G → Prop) (X : AddSubgroup G) (hx : p X) :
    ∃ P, P ≤ X ∧ p P ∧ ∀ I : AddSubgroup G, I ≤ P → p I → P ≤ I := by
  let candidates : Set (AddSubgroup G) := {P | P ≤ X ∧ p P}
  have hCandidates : candidates.Nonempty := ⟨X, le_rfl, hx⟩
  obtain ⟨P, hP⟩ := Set.Finite.exists_minimal (Set.toFinite candidates) hCandidates
  have hPX : P ≤ X := hP.1.1
  exact ⟨P, hPX, hP.1.2, fun I hIP hI => hP.2 ⟨hIP.trans hPX, hI⟩ hIP⟩

/-- An inclusion-minimal subgroup is least if the predicate is closed under intersections. -/
theorem exists_least_subgroup (p : AddSubgroup G → Prop) (hex : ∃ X, p X)
    (hint : ∀ X Y, p X → p Y → p (X ⊓ Y)) :
    ∃ L, p L ∧ ∀ X, p X → L ≤ X := by
  obtain ⟨X, hX⟩ := hex
  obtain ⟨L, _, hL, hMin⟩ := exists_minimal_subgroup p X hX
  exact ⟨L, hL, fun Y hY => (hMin (L ⊓ Y) inf_le_left (hint L Y hL hY)).trans inf_le_right⟩

end SS3
