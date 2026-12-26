import SS3.LowJoin

/-! Equality in the weighted core inequality for the least low subgroup. -/

namespace SS3

variable {G E : Type*} [AddCommGroup G] [Finite G] [Finite E]
variable {M : Matroid E} {W : E → Set G} {L J : AddSubgroup G}

local notation "D" => defect (sums M W) (profile M W)

/-- The two losses of core cardinality balance with their respective subgroup orders. -/
theorem LeastLow.core_identity (hl : LeastLow M W L) (hb : Bad M W) (hj : Actual M W J)
    (hn : ¬ L ≤ J) :
    Nat.card (J ⊓ L : AddSubgroup G) * (core J (sums M W) \ core (J ⊔ L) (sums M W)).ncard =
      Nat.card J * (core (J ⊓ L) (sums M W) \ core L (sums M W)).ncard := by
  let S := sums M W
  let i := Nat.card (J ⊓ L : AddSubgroup G)
  let j := Nat.card J
  have hN : Narrow M W J := hb.defect_le hj
  obtain ⟨hDJ, hDI⟩ := hb.defect_eq_double_of_least_low hl hN hn
  have hDL : D L = Nat.card L := le_antisymm hl.1 (hb.defect_lower L)
  have hK : Low M W (J ⊔ L) := by
    rw [sup_comm J L]
    exact hb.low_join hl.1 hN hn
  have hDK : D (J ⊔ L) = Nat.card (J ⊔ L : AddSubgroup G) :=
    le_antisymm hK (hb.defect_lower (J ⊔ L))
  have hdefect : i * D (J ⊔ L) + j * D (J ⊓ L) = i * D J + j * D L := by
    have hmul : i * Nat.card (J ⊔ L : AddSubgroup G) = j * Nat.card L :=
      (Nat.mul_comm _ _).trans (card_sup_mul_inf J L)
    rw [hDK, hDI, hDJ, hDL, hmul]
    change j * Nat.card L + j * (2 * i) = i * (2 * j) + j * Nat.card L
    rw [Nat.mul_left_comm i 2 j, Nat.mul_comm i j, Nat.mul_left_comm 2 j i, Nat.add_comm]
  have hrestore := meet_total J L (profile M W)
  rw [← hb.defect_add (J ⊔ L), ← hb.defect_add (J ⊓ L), ← hb.defect_add J, ← hb.defect_add L]
    at hrestore
  simp only [Nat.mul_add] at hrestore
  have hcore : i * (core J S).ncard + j * (core L S).ncard =
      i * (core (J ⊔ L) S).ncard + j * (core (J ⊓ L) S).ncard := by
    have hle := core_meet_total J L S
    dsimp only [i, j, S] at hdefect hle ⊢
    omega
  have hleft := Set.ncard_sdiff_add_ncard_of_subset
    (core_antitone S (le_sup_left : J ≤ J ⊔ L))
  have hright := Set.ncard_sdiff_add_ncard_of_subset
    (core_antitone S (inf_le_right : J ⊓ L ≤ L))
  rw [← hleft, ← hright, Nat.mul_add, Nat.mul_add] at hcore
  change i * (core J S \ core (J ⊔ L) S).ncard = j * (core (J ⊓ L) S \ core L S).ncard
  omega

end SS3
