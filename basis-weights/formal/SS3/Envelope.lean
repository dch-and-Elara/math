import SS3.Budget
import SS3.Cover
import SS3.Restore

/-! Replace adjusted ceilings by true coset maxima and use all full cosets of S. -/
open Set Journal.Weights
open scoped Classical Pointwise Matroid
noncomputable section
namespace SS3

variable {E G : Type*} [AddCommGroup G] [Finite G] [Finite E]
variable {M : Matroid E} {W : E → Set G} {H : AddSubgroup G}

theorem Bad.restore_le_ceiling (hb : Bad M W) {e : E} (he : M.IsNonloop e) (g : G) :
    restore (periods (W e)) (profile M W) g ≤ ceilingProfile M W e g := by
  refine restore_le _ _ _ _ fun x hx => ?_
  exact (hb.le_ceiling he (g + x)).trans_eq (hb.ceiling_invariant he g x hx)

theorem Bad.restoration_cost (hb : Bad M W) {e : E} (he : M.IsNonloop e) :
    total (restore (periods (W e)) (profile M W)) - mass M W ≤ loss M W e := by
  have h := total_mono (hb.restore_le_ceiling he)
  have h' := hb.loss_add_mass he
  omega

theorem Bad.envelope (hb : Bad M W) (hH : Actual M W H) :
    Envelope (sums M W) (profile M W) H := by
  obtain ⟨e,he,rfl⟩ := hH
  have hsub : through M W e ⊆ core (periods (W e)) (sums M W) :=
    subset_core (through_subset_sums M W e he) (through_periods M W hb.sat e he).symm.le
  exact (total_mono (hb.restore_le_ceiling he)).trans
    ((hb.ceiling_total_le he).trans (Nat.add_le_add_right (Set.ncard_le_ncard hsub) _))

omit [Finite E] [Finite G] in
theorem Bad.total_excess (hb : Bad M W) :
    (sums M W).ncard + 3 ≤ total (profile M W) := hb.excess

theorem Bad.partial_budget (hb : Bad M W) (hH : Actual M W H) :
    surplus M W + partialMass (sums M W) H +
      (total (restore H (profile M W)) - mass M W) ≤ 2 * Nat.card H := by
  have h := hb.envelope hH
  unfold Envelope at h
  have h0 : mass M W ≤ total (restore H (profile M W)) :=
    total_mono (le_restore H (profile M W))
  have h1 := Set.ncard_sdiff_add_ncard_of_subset (core_subset H (sums M W))
  have h2 := hb.excess
  unfold surplus partialMass
  omega

theorem Bad.partial_bound (hb : Bad M W) (hH : Actual M W H) :
    partialMass (sums M W) H + 3 ≤ 2 * Nat.card H := by
  have h := hb.partial_budget hH
  unfold surplus at h
  have := hb.excess
  omega

theorem Bad.exact_of_extreme (hb : Bad M W) (hH : Actual M W H)
    (hex : 2 * Nat.card H ≤ partialMass (sums M W) H + 3) :
    Invariant H (profile M W) ∧ surplus M W = 3 := by
  have h := hb.partial_budget hH
  have hm := hb.excess
  have ht : total (profile M W) = mass M W := rfl
  have hlo := total_mono (le_restore H (profile M W))
  have hs : 3 ≤ surplus M W := by unfold surplus; omega
  have he := eq_of_total_eq (le_restore H (profile M W)) (by omega)
  exact ⟨he.symm ▸ restore_invariant H (profile M W), by omega⟩

end SS3
