import SS3.Minimum
import SS3.RestorationCost

namespace SS3

variable {G : Type*} [AddCommGroup G] [Finite G]

/-- Every subgroup satisfying the restoration budget contains an inclusion-minimal
subgroup satisfying its own budget. -/
theorem exists_min_restore (X : AddSubgroup G) (R : G → ℕ) (a : ℕ)
    (hx : total (restore X R) ≤ a + Nat.card X) :
    ∃ P : AddSubgroup G, P ≤ X ∧ total (restore P R) ≤ a + Nat.card P ∧
      ∀ I : AddSubgroup G, I ≤ P → total (restore I R) ≤ a + Nat.card I → P ≤ I := by
  classical
  have hex : ∃ n : ℕ, ∃ P : AddSubgroup G,
      P ≤ X ∧ total (restore P R) ≤ a + Nat.card P ∧ Nat.card P = n :=
    ⟨Nat.card X, X, le_rfl, hx, rfl⟩
  obtain ⟨P, hPX, hP, hcard⟩ := Nat.find_spec hex
  refine ⟨P, hPX, hP, fun I hIP hI => ?_⟩
  have hle : Nat.card P ≤ Nat.card I := by
    rw [hcard]
    exact Nat.find_min' hex ⟨I, hIP.trans hPX, hI, rfl⟩
  exact (AddSubgroup.eq_of_le_of_card_ge hIP hle).ge

/-- The trivial subgroup leaves the rank profile unchanged. -/
theorem restore_bot_eq (R : G → ℕ) : restore ⊥ R = R := by
  funext g
  refine le_antisymm ?_ (le_restore ⊥ R g)
  apply restore_le
  intro t ht
  simp [AddSubgroup.mem_bot.mp ht]

end SS3
