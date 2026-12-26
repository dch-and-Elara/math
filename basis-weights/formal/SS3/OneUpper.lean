import SS3.OneCompletion
import SS3.PartStructure
import SS3.MultiHole
import SS3.Minimum
import SS3.Descent

/-! A minimum local period with only one partial row must have the lower
residue, irrespective of its order. -/
namespace SS3
open Set Journal.Weights
variable {G E : Type*} [AddCommGroup G] [Finite G] [Finite E]
variable {M : Matroid E} {W : E → Set G} {X : AddSubgroup G}

theorem Bad.one_row_lower (hb : Bad M W) (hX : Minimum M W X)
    (h : (partRows (sums M W) X).ncard = 1) :
    total (restore X (profile M W)) = (core X (sums M W)).ncard + Nat.card X := by
  let S := sums M W
  obtain ⟨T,hst,ht,hcard,hrow⟩ := one_completion h
  have hholes : 2 ≤ (T \ sums M W).ncard := by
    have hsucc := hb.completion_bound hst ht (by
      have henv := hb.envelope hX.1
      unfold Envelope at henv
      omega)
    have he := hb.total_excess
    have hu := ncard_sdiff_add_ncard_of_subset hst
    omega
  obtain ⟨a,ha,b,hb',hab,hx⟩ := one_completion_holes h hrow hholes
  obtain ⟨J,hJ,hj⟩ := hb.missing_direction (sub_ne_zero.mpr hab)
  obtain ⟨z,hz,hz'⟩ := realization_core hb hJ (show ¬ X ≤ J from fun h => hj (h hx))
  have hF := (hrow z ⟨core_subset J S hz,hz'⟩).trans (row_in_completed_core hst ht hz)
  have hgain := core_gain_two hst (hF ha) (hF hb') ha.2 hb'.2 hj
  exact (hb.residue hX.1).resolve_right fun hhi =>
    hb.no_two_column_gain hJ (hX.2 J hJ) hhi.symm (crossing_lower hz hz') ht hcard hgain

theorem Bad.partRows_pos (hb : Bad M W) (hX : Actual M W X) :
    0 < (partRows (sums M W) X).ncard := by
  have h := partialMass_le_partRows_ncard_mul (sums M W) X
  have h0 := hb.partial_ge_two hX
  by_contra! hn
  rw [Nat.eq_zero_of_le_zero hn,zero_mul] at h
  omega

theorem Bad.two_rows_upper (hb : Bad M W) (hX : Minimum M W X)
    (h : total (restore X (profile M W)) = (core X (sums M W)).ncard + 2 * Nat.card X) :
    2 ≤ (partRows (sums M W) X).ncard := by
  have hp := hb.partRows_pos hX.1
  have hx := hb.order_ge_three hX.1
  by_contra! hn
  have he := hb.one_row_lower hX (by omega)
  omega

theorem Bad.order_three_cases (hb : Bad M W) (hX : Actual M W X) (hx : Nat.card X = 3) :
    let S := sums M W
    (2 ≤ partialMass S X ∧ partialMass S X ≤ 3 ∧
      (partRows S X).ncard = partialMass S X ∧ ∀ z ∈ S \ core X S, S ∩ orbit X z = {z}) ∨
    (partialMass S X = 3 ∧ (partRows S X).ncard = 2 ∧
      ∃ a b c : G, a ≠ b ∧ b - a ∈ X ∧ c - a ∉ X ∧ S \ core X S = {a, b, c}) := by
  have hm : Minimum M W X := ⟨hX,fun _ h => hx.trans_le (hb.order_ge_three h)⟩
  have hlow := hb.partial_ge_two hX
  have hsub := hb.partial_bound hX
  have hrow := hb.two_rows_upper hm (hb.high_exact hX (by omega))
  exact (two_or_three_partial_cases _ _ (by omega) hrow).imp_left fun h =>
    ⟨hlow,by omega,h⟩

end SS3
