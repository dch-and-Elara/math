import SS3.Grid
import SS3.Composition
import SS3.Prime
import SS3.Hole
import SS3.Singleton

/-! The upper residue cannot have a single partial row with multiple holes.
We use the gap for the completed core, avoiding any assumptions on the other grids. -/
namespace SS3
open Set Journal.Weights
variable {G E : Type*} [AddCommGroup G] [Finite G] [Finite E]
variable {M : Matroid E} {W : E → Set G} {X J : AddSubgroup G}

omit [Finite G] [Finite E] in
/-- Each nonzero direction is omitted by some actual period. -/
theorem Bad.missing_direction (hb : Bad M W) {d : G} (hd : d ≠ 0) :
    ∃ J, Actual M W J ∧ d ∉ J := by
  by_contra! h
  exact no_bad_of_common_actual_period hb ⟨d, hd, h⟩

/-- A crossing and two newly filled columns contradict a positive integral gap. -/
theorem Bad.no_two_column_gain (hb : Bad M W) (hJ : Actual M W J)
    (hsize : Nat.card X ≤ Nat.card J)
    (hc : (core X (sums M W)).ncard + 2 * Nat.card X =
      total (restore X (profile M W)))
    (hcross : Nat.card (X ⊓ J : AddSubgroup G) ≤ partialMass (sums M W) X)
    {T : Set G} (ht : X ≤ periods T)
    (hcard : T.ncard = (core X (sums M W)).ncard + Nat.card X)
    (hgain : (core J (sums M W)).ncard + 2 * Nat.card J ≤ (core J T).ncard) : False := by
  let R := profile M W
  let S := sums M W
  let w := Nat.card (X ⊓ J : AddSubgroup G)
  have hw : 0 < w := Nat.card_pos
  have hd : w ∣ Nat.card X := AddSubgroup.card_dvd_of_le inf_le_left
  obtain ⟨n,hn⟩ := hd
  rw [Nat.mul_comm] at hn
  have hq : 0 < Nat.card X := Nat.card_pos
  have hpos : 0 < n := Nat.pos_of_mul_pos_right (hn ▸ hq : 0 < n * w)
  have hk : Nat.card (X ⊔ J : AddSubgroup G) = n * Nat.card J := by
    apply Nat.eq_of_mul_eq_mul_right hw
    rw [Nat.mul_right_comm n, ← hn]
    exact card_sup_mul_inf X J
  have hg := hb.completed_gap ht (by omega) J
  rw [hk] at hg
  have hcost := total_restore_cost X J R n hn
  have hr : S.ncard + 3 ≤ total R := hb.total_excess
  have henv : total (restore J R) ≤ (core J S).ncard + 2 * Nat.card J := hb.envelope hJ
  have hcj : (core J T).ncard ≤ T.ncard := ncard_le_ncard (core_subset J T)
  have hdef := restore_total_ge J R
  have he := partial_add_core X S
  change w ≤ partialMass S X at hcross
  change (core J S).ncard + 2 * Nat.card J ≤ (core J T).ncard at hgain
  change T.ncard = (core X S).ncard + Nat.card X at hcard
  change (core X S).ncard + 2 * Nat.card X = total (restore X R) at hc
  change (core J T).ncard + n * Nat.card J ≤ total (restore J (restore X R)) at hg
  have hl : total (restore J R) - total R + w + (T.ncard - (core J T).ncard) + 1 ≤ Nat.card J := by omega
  have hu := Nat.mul_le_mul_left n hl
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_one, ← hn] at hu
  have hz := Nat.mul_le_mul_right (T.ncard - (core J T).ncard) (show 1 ≤ n from hpos)
  rw [one_mul] at hz
  omega

end SS3
