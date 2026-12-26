import SS3.MeetExact

open Set

namespace SS3

variable {G : Type*} [Finite G] [AddCommGroup G]

/-- The meet inequality for core cardinalities, obtained from the restoration
totals of the complement indicator. -/
theorem core_meet_total (X J : AddSubgroup G) (S : Set G) :
    Nat.card (X ⊓ J : AddSubgroup G) * (core X S).ncard +
      Nat.card X * (core J S).ncard ≤
    Nat.card (X ⊓ J : AddSubgroup G) * (core (X ⊔ J) S).ncard +
      Nat.card X * (core (X ⊓ J) S).ncard := by
  classical
  let R (g : G) : ℕ := if g ∈ S then 0 else 1
  have hrestore (H : AddSubgroup G) (g : G) :
      restore H R g = if g ∈ core H S then 0 else 1 := by
    by_cases hg : g ∈ core H S
    · rw [ite_eq_left hg]
      exact Nat.eq_zero_of_le_zero (restore_le H R g 0 (fun a ha => by simp [R, hg a ha]))
    · rw [ite_eq_right hg]
      refine le_antisymm (restore_le H R g 1 (fun a _ => ?_)) ?_
      · by_cases h : g + a ∈ S <;> simp [R, h]
      · change ¬ (∀ a ∈ H, g + a ∈ S) at hg
        simp only [not_forall] at hg
        obtain ⟨a, ha, hmiss⟩ := hg
        have hle := le_restore H R (g + a)
        rw [restore_invariant H R g a ha] at hle
        simpa only [R, ite_eq_right hmiss] using hle
  have htotal (H : AddSubgroup G) :
      total (restore H R) + (core H S).ncard = Nat.card G := by
    have hcount : total (restore H R) = (core H S)ᶜ.ncard := by
      simp_rw [total, hrestore]
      simpa only [mem_compl_iff, ite_not] using finsum_mem (core H S)ᶜ
    rw [hcount, ncard_compl_add_ncard]

  let w := Nat.card (X ⊓ J : AddSubgroup G)
  let q := Nat.card X
  have hbalance (H K : AddSubgroup G) :
      (w * total (restore H R) + q * total (restore K R)) +
        (w * (core H S).ncard + q * (core K S).ncard) =
      w * Nat.card G + q * Nat.card G := by
    rw [add_add_add_comm, ← Nat.mul_add, ← Nat.mul_add, htotal H, htotal K]
  have hmeet := meet_total X J R
  have hlocals := hbalance X J
  have hjoin_meet := hbalance (X ⊔ J) (X ⊓ J)
  dsimp only [w, q] at hlocals hjoin_meet
  omega

end SS3
