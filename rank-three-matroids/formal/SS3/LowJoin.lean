import SS3.Lattice

/-! Joins with a low subgroup and equality in the least-low case. -/

namespace SS3

variable {G E : Type*} [AddCommGroup G] [Finite G]
variable {M : Matroid E} {W : E → Set G} {L J : AddSubgroup G}

local notation "D" => defect (sums M W) (profile M W)

private theorem Bad.scaled_meet_defect (hb : Bad M W) (hl : Low M W L) (m : ℕ)
    (hk : (m + 1) * Nat.card (J ⊔ L : AddSubgroup G) ≤ D (J ⊔ L)) :
    Nat.card J * (m * Nat.card L + D (J ⊓ L)) ≤ Nat.card (J ⊓ L : AddSubgroup G) * D J := by
  let i := Nat.card (J ⊓ L : AddSubgroup G)
  let j := Nat.card J
  let l := Nat.card L
  let k := Nat.card (J ⊔ L : AddSubgroup G)
  have hmul : i * k = j * l := (Nat.mul_comm i k).trans (card_sup_mul_inf J L)
  have hmeet : i * D (J ⊔ L) + j * D (J ⊓ L) ≤ i * D J + j * D L := hb.defect_meet J L
  have hupper : j * D L ≤ j * l := Nat.mul_le_mul_left j hl
  have hlower : i * ((m + 1) * k) ≤ i * D (J ⊔ L) := Nat.mul_le_mul_left i hk
  rw [Nat.mul_left_comm i (m + 1) k, hmul, Nat.add_mul, Nat.one_mul] at hlower
  change j * (m * l + D (J ⊓ L)) ≤ i * D J
  rw [Nat.mul_add, Nat.mul_left_comm j m l]
  omega

/-- Joining a low subgroup with a narrow subgroup that does not contain it gives a low subgroup. -/
theorem Bad.low_join (hb : Bad M W) (hl : Low M W L) (hj : Narrow M W J)
    (hn : ¬ L ≤ J) : Low M W (L ⊔ J) := by
  by_contra hlow
  have hjoin : ¬ Low M W (J ⊔ L) := by rwa [sup_comm J L]
  let i := Nat.card (J ⊓ L : AddSubgroup G)
  let j := Nat.card J
  have hmeet : j * (Nat.card L + D (J ⊓ L)) ≤ i * D J := by
    simpa only [Nat.one_mul] using hb.scaled_meet_defect hl 1 (hb.defect_double hjoin)
  have hscaled : i * D J ≤ j * (2 * i) := by
    calc
      i * D J ≤ i * (2 * j) := Nat.mul_le_mul_left i hj
      _ = j * (2 * i) := by
        rw [Nat.mul_left_comm i 2 j, Nat.mul_comm i j, Nat.mul_left_comm 2 j i]
  have hsum := Nat.le_of_mul_le_mul_left (hmeet.trans hscaled) (show 0 < j from Nat.card_pos)
  have hproper : J.addSubgroupOf L ≠ ⊤ := fun he => hn (AddSubgroup.addSubgroupOf_eq_top.mp he)
  have hindex : 2 ≤ J.relIndex L := AddSubgroup.one_lt_index_of_ne_top hproper
  have hsize : 2 * i ≤ Nat.card L :=
    (Nat.mul_le_mul_right i hindex).trans_eq (J.relIndex_mul_card L)
  have hpos := hb.defect_ge_three (J ⊓ L)
  omega

/-- The join of two low subgroups is low. -/
theorem Bad.low_join_of_low (hb : Bad M W) (hl : Low M W L) (hj : Low M W J) :
    Low M W (L ⊔ J) := by
  by_cases h : L ≤ J
  · simpa only [sup_of_le_right h] using hj
  · have hj' : Narrow M W J := (show D J ≤ Nat.card J from hj).trans (by omega)
    exact hb.low_join hl hj' h

/-- A narrow subgroup missing the least low subgroup attains defect two, as does their meet. -/
theorem Bad.defect_eq_double_of_least_low (hb : Bad M W) (hl : LeastLow M W L)
    (hj : Narrow M W J) (hn : ¬ L ≤ J) :
    D J = 2 * Nat.card J ∧ D (J ⊓ L) = 2 * Nat.card (J ⊓ L : AddSubgroup G) := by
  have hnot : ¬ Low M W (J ⊓ L) := fun hlow => hn ((hl.2 _ hlow).trans inf_le_left)
  have hI := le_antisymm (hb.narrow_inf_low hj hl.1) (hb.defect_double hnot)
  let i := Nat.card (J ⊓ L : AddSubgroup G)
  let j := Nat.card J
  have hmeet : j * D (J ⊓ L) ≤ i * D J := by
    simpa only [Nat.zero_mul, Nat.zero_add] using
      hb.scaled_meet_defect hl.1 0 (by
        simpa only [Nat.zero_add, Nat.one_mul] using hb.defect_lower (J ⊔ L))
  have hscaled : i * (2 * j) ≤ i * D J := by
    calc
      i * (2 * j) = j * (2 * i) := by
        rw [Nat.mul_left_comm i 2 j, Nat.mul_comm i j, Nat.mul_left_comm 2 j i]
      _ = j * D (J ⊓ L) := by rw [hI]
      _ ≤ i * D J := hmeet
  exact ⟨le_antisymm hj (Nat.le_of_mul_le_mul_left hscaled (show 0 < i from Nat.card_pos)), hI⟩

end SS3
