import Std

namespace Journal.Determinant

universe u

/-- A bounded natural-valued function on an inhabited type attains a maximum. -/
theorem exists_maximum_of_bound {α : Type u} [Nonempty α] (f : α → Nat)
    (bound : Nat) (hbound : ∀ x, f x ≤ bound) : ∃ x, ∀ y, f y ≤ f x := by
  induction bound with
  | zero =>
    obtain ⟨x⟩ := ‹Nonempty α›
    exact ⟨x, fun y => Nat.le_trans (hbound y) (Nat.zero_le _)⟩
  | succ bound ih =>
    classical
    by_cases h : ∃ x, f x = bound + 1
    · obtain ⟨x, hx⟩ := h
      refine ⟨x, fun y => ?_⟩
      rw [hx]
      exact hbound y
    · apply ih
      intro x
      have hx := hbound x
      have hne : f x ≠ bound + 1 := fun he => h ⟨x, he⟩
      omega

#print axioms exists_maximum_of_bound

end Journal.Determinant
