import SS3.Composition
import SS3.RestorationCost
import SS3.Gap

namespace SS3

variable {G : Type*} [Finite G] [AddCommGroup G]

private theorem meet_cost_aux (X J : AddSubgroup G) (R : G → ℕ) :
    let A := X ⊓ J
    let d (T : AddSubgroup G) := total (restore T R) - total R
    Nat.card A * d (X ⊔ J) + Nat.card X * d A ≤
      Nat.card A * d X + Nat.card X * d J := by
  let A := X ⊓ J
  let d (T : AddSubgroup G) := total (restore T R) - total R
  have hAX : A ≤ X := inf_le_left
  have hAJ : A ≤ J := inf_le_right
  have habsX : restore X (restore A R) = restore X R := by
    rw [← restore_sup_eq X A R, sup_of_le_left hAX]
  have habsJ : restore J (restore A R) = restore J R := by
    rw [← restore_sup_eq J A R, sup_of_le_left hAJ]
  obtain ⟨n, hn⟩ := AddSubgroup.card_dvd_of_le hAX
  have hindex : Nat.card X = n * Nat.card A := hn.trans (Nat.mul_comm _ _)
  have hcost := total_restore_cost X J (restore A R) n hindex
  rw [habsX, habsJ, ← restore_sup_eq J X R, sup_comm J X] at hcost
  have hA := restore_total_ge A R
  have hJ := restore_total_ge J (restore A R)
  rw [habsJ] at hJ
  have hdiff : total (restore J R) - total (restore A R) = d J - d A := by
    dsimp only [d]
    omega
  rw [hdiff] at hcost
  have hinc : d (X ⊔ J) ≤ d X + n * (d J - d A) := by
    dsimp only [d] at hcost ⊢
    omega
  have hweighted := Nat.mul_le_mul_left (Nat.card A) hinc
  rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm (Nat.card A) n, ← hindex] at hweighted
  have hAdJ : d A ≤ d J := tsub_le_tsub_right hJ _
  change Nat.card A * d (X ⊔ J) + Nat.card X * d A ≤
    Nat.card A * d X + Nat.card X * d J
  calc
    _ ≤ (Nat.card A * d X + Nat.card X * (d J - d A)) + Nat.card X * d A :=
      Nat.add_le_add_right hweighted _
    _ = _ := by rw [Nat.add_assoc, ← Nat.mul_add, Nat.sub_add_cancel hAdJ]

/-- The cost of restoring over the join, with the meet correction. -/
theorem meet_cost (X J : AddSubgroup G) (R : G → ℕ) :
    let A := X ⊓ J
    let q := Nat.card X
    let w := Nat.card A
    let d (T : AddSubgroup G) := total (restore T R) - total R
    w * d (X ⊔ J) + (q - w) * d A ≤ w * d X + q * d J := by
  dsimp only
  exact (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) _).trans
    (meet_cost_aux X J R)

/-- The meet-corrected cost bound with `J` as the first restoration. -/
theorem meet_cost_swap (X J : AddSubgroup G) (R : G → ℕ) :
    let A := X ⊓ J
    let h := Nat.card J
    let w := Nat.card A
    let d (T : AddSubgroup G) := total (restore T R) - total R
    w * d (X ⊔ J) + (h - w) * d A ≤ w * d J + h * d X := by
  dsimp only
  simpa only [inf_comm J X, sup_comm J X] using meet_cost J X R

/-- If the cost for `J` is already incurred at the meet, adjoining `J` to `X` adds no cost. -/
theorem join_cost_eq_of_meet_cost_eq (X J : AddSubgroup G) (R : G → ℕ)
    (he : total (restore J R) - total R = total (restore (X ⊓ J) R) - total R) :
    total (restore (X ⊔ J) R) - total R = total (restore X R) - total R := by
  have hcost := meet_cost_aux X J R
  dsimp only at hcost
  rw [he] at hcost
  have hupper := Nat.le_of_mul_le_mul_left (Nat.le_of_add_le_add_right hcost) Nat.card_pos
  have hlower : total (restore X R) ≤ total (restore (X ⊔ J) R) := by
    rw [sup_comm X J, restore_sup_eq J X R]
    exact restore_total_ge J (restore X R)
  exact le_antisymm hupper (tsub_le_tsub_right hlower _)

end SS3
