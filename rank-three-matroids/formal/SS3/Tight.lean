import SS3.Lattice
import SS3.Envelope

open Set Journal.Weights

namespace SS3

variable {E G : Type*} [AddCommGroup G] [Finite G] [Finite E]
variable {M : Matroid E} {W : E → Set G}

/-- At full local defect, both comparisons in the local envelope are equalities. -/
theorem Bad.tight_actual (hb : Bad M W) {e : E} (he : M.IsNonloop e)
    (h : defect (sums M W) (profile M W) (periods (W e)) = 2 * Nat.card (periods (W e))) :
    through M W e = core (periods (W e)) (sums M W) ∧
      ceilingProfile M W e = restore (periods (W e)) (profile M W) := by
  have hsub : through M W e ⊆ core (periods (W e)) (sums M W) :=
    subset_core (through_subset_sums M W e he) (through_periods M W hb.sat e he).symm.le
  have hcard := Set.ncard_le_ncard hsub
  have hpoint := hb.restore_le_ceiling he
  have htotal := total_mono hpoint
  have hceiling := hb.ceiling_total_le he
  have hdefect := hb.defect_add (periods (W e))
  rw [h] at hdefect
  refine ⟨Set.eq_of_subset_of_ncard_le hsub ?_, (eq_of_total_eq hpoint ?_).symm⟩
  · omega
  · omega

/-- Nonloops with the same period group at full local defect have the same
set of sums through the element. -/
theorem Bad.through_eq_of_tight_periods (hb : Bad M W) {e f : E}
    (he : M.IsNonloop e) (hf : M.IsNonloop f) (hperiods : periods (W e) = periods (W f))
    (h : defect (sums M W) (profile M W) (periods (W e)) = 2 * Nat.card (periods (W e))) :
    through M W e = through M W f := by
  have hf_tight : defect (sums M W) (profile M W) (periods (W f)) = 2 * Nat.card (periods (W f)) :=
    hperiods ▸ h
  rw [(hb.tight_actual he h).1, (hb.tight_actual hf hf_tight).1, hperiods]

end SS3
