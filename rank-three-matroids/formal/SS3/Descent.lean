import SS3.MinRestore
import SS3.CompletionGain
import SS3.MeetExact

/-! Descent for periodic completions by intersecting a smallest restoring subgroup
with an actual period missing one of its directions. -/
namespace SS3
open Set Journal.Weights
variable {G E : Type*} [AddCommGroup G] [Finite G] [Finite E]
variable {M : Matroid E} {W : E → Set G} {X : AddSubgroup G} {T : Set G}

/-- An upper envelope of width one period over a completion bounds the
unrestored profile to within one point of the completion. -/
theorem Bad.completion_bound (hb : Bad M W) (hst : sums M W ⊆ T)
    (ht : X ≤ periods T) (hx : total (restore X (profile M W)) ≤ T.ncard + Nat.card X) :
    total (profile M W) ≤ T.ncard + 1 := by
  by_contra! h
  let R := profile M W
  obtain ⟨P,hp,hupper,hmin⟩ := exists_min_restore X R T.ncard hx
  have hne : P ≠ ⊥ := by
    intro he
    rw [he,restore_bot_eq,AddSubgroup.card_bot] at hupper
    exact h.not_ge hupper
  obtain ⟨J,hJ,hn⟩ := exists_actual_not_ge hb hne
  have hpT := hp.trans ht
  have hgain := hb.completed_gain hJ hn hst hpT
  have hj : total (restore J R) ≤ (core J T).ncard + Nat.card J := by
    have henv : total (restore J R) ≤ (core J (sums M W)).ncard + 2 * Nat.card J :=
      hb.envelope hJ
    omega
  have hpos : T.ncard < total (restore P R) :=
    (Nat.lt_of_succ_lt h).trans_le (restore_total_ge P R)
  have hgap := hb.completed_gap hpT hpos J
  rw [← restore_sup_eq, sup_comm J P] at hgap
  have hmeet := meet_total_le P J R T.ncard (core J T).ncard hupper hj hgap
  exact hn ((hmin (P ⊓ J) inf_le_left hmeet).trans inf_le_right)

/-- No single missing point can turn the image into a set with an actual period.
There is no order, primality or disjointness hypothesis. -/
theorem Bad.no_single_hole (hb : Bad M W) (hX : Actual M W X)
    {y : G} (hy : y ∉ sums M W) (hi : X ≤ periods (insert y (sums M W))) : False := by
  let S := sums M W
  let T := insert y S
  have hst : S ⊆ T := subset_insert _ _
  have hn : T.ncard = S.ncard + 1 := ncard_insert_of_notMem hy
  have hlt : (core X S).ncard < T.ncard :=
    (ncard_le_ncard (core_subset X S)).trans_lt (by omega)
  have hcard : (core X S).ncard + Nat.card X ≤ T.ncard := by
    by_contra! h
    exact no_gap_between_multiples (card_dvd_ncard_core X S) (card_dvd_of_periods X T hi) hlt h
  have henv : total (restore X (profile M W)) ≤ (core X S).ncard + 2 * Nat.card X :=
    hb.envelope hX
  have hl := hb.completion_bound hst hi (by omega)
  have he : S.ncard + 3 ≤ total (profile M W) := hb.total_excess
  change total (profile M W) ≤ T.ncard + 1 at hl
  omega

end SS3
