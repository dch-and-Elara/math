import SS3.MeetCost

namespace SS3

variable {G : Type*} [Finite G] [AddCommGroup G]

/-- The exact meet inequality expressed in restoration totals. -/
theorem meet_total (X J : AddSubgroup G) (R : G → ℕ) :
    Nat.card (X ⊓ J : AddSubgroup G) * total (restore (X ⊔ J) R) +
      Nat.card X * total (restore (X ⊓ J) R) ≤
    Nat.card (X ⊓ J : AddSubgroup G) * total (restore X R) +
      Nat.card X * total (restore J R) := by
  let A := X ⊓ J
  have habs (H : AddSubgroup G) (h : A ≤ H) : restore H (restore A R) = restore H R := by
    rw [← restore_sup_eq H A R, sup_of_le_left h]
  have hX := habs X inf_le_left
  have hJ := habs J inf_le_right
  obtain ⟨n, hn⟩ := AddSubgroup.card_dvd_of_le (show A ≤ X from inf_le_left)
  have hindex : Nat.card X = n * Nat.card A := hn.trans (Nat.mul_comm _ _)
  have hcost := total_restore_cost X J (restore A R) n hindex
  rw [hX, hJ, ← restore_sup_eq J X R, sup_comm J X] at hcost
  have hweighted := Nat.mul_le_mul_left (Nat.card A) hcost
  rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm (Nat.card A) n, ← hindex] at hweighted
  have hle := restore_total_ge J (restore A R)
  rw [hJ] at hle
  calc
    _ ≤ (Nat.card A * total (restore X R) +
        Nat.card X * (total (restore J R) - total (restore A R))) +
        Nat.card X * total (restore A R) := Nat.add_le_add_right hweighted _
    _ = _ := by rw [Nat.add_assoc, ← Nat.mul_add, Nat.sub_add_cancel hle]

/-- Bounds on the two totals and their join give a bound on the meet total. -/
theorem meet_total_le (P J : AddSubgroup G) (R : G → ℕ) (a b : ℕ)
    (hp : total (restore P R) ≤ a + Nat.card P)
    (hj : total (restore J R) ≤ b + Nat.card J)
    (hk : b + Nat.card (P ⊔ J : AddSubgroup G) ≤ total (restore (P ⊔ J) R)) :
    total (restore (P ⊓ J) R) ≤ a + Nat.card (P ⊓ J : AddSubgroup G) := by
  let p := Nat.card P
  let j := Nat.card J
  let k := Nat.card (P ⊔ J : AddSubgroup G)
  let w := Nat.card (P ⊓ J : AddSubgroup G)
  have hcard : w * k = j * p :=
    (Nat.mul_comm w k).trans ((card_sup_mul_inf P J).trans (Nat.mul_comm p j))
  have hmeet := meet_total J P R
  rw [inf_comm J P, sup_comm J P] at hmeet
  have hcancel : w * (b + k) + j * total (restore (P ⊓ J) R) ≤
      w * (b + k) + j * (a + w) := calc
    _ ≤ w * total (restore (P ⊔ J) R) + j * total (restore (P ⊓ J) R) :=
      Nat.add_le_add_right (Nat.mul_le_mul_left w hk) _
    _ ≤ w * total (restore J R) + j * total (restore P R) := hmeet
    _ ≤ w * (b + j) + j * (a + p) :=
      Nat.add_le_add (Nat.mul_le_mul_left w hj) (Nat.mul_le_mul_left j hp)
    _ = _ := by
      rw [Nat.mul_add w b k, hcard]
      ring
  exact Nat.le_of_mul_le_mul_left (Nat.le_of_add_le_add_left hcancel) Nat.card_pos

end SS3
