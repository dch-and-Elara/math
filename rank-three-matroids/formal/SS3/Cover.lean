import SS3.Model
import SS3.Local

open Set Journal.Weights
open scoped Matroid Pointwise

namespace SS3

variable {E G : Type*} [AddCommGroup G]

private theorem rankPos_of_bad {M : Matroid E} {W : E → Set G} (hb : Bad M W) : M.RankPos := by
  refine (Matroid.rankPos_iff M).2 fun hB => ?_
  have hr := hb.rank_eq
  simp [rank, ← hB.encard_eq_eRank] at hr

private theorem through_subset_core {M : Matroid E} {W : E → Set G} (hb : Bad M W)
    {e : E} (he : M.IsNonloop e) : through M W e ⊆ core (periods (W e)) (sums M W) :=
  subset_core (through_subset_sums M W e he) (le_of_eq (through_periods M W hb.sat e he).symm)

theorem every_sum_covered {M : Matroid E} {W : E → Set G} (hb : Bad M W) {z : G}
    (hz : z ∈ sums M W) : ∃ J, Actual M W J ∧ z ∈ core J (sums M W) := by
  have : M.RankPos := rankPos_of_bad hb
  obtain ⟨B, hB, f, hf, hsum⟩ := hz
  obtain ⟨e, heB⟩ := hB.nonempty
  have he := hB.indep.isNonloop_of_mem heB
  refine ⟨periods (W e), ⟨e, he, rfl⟩, through_subset_core hb he ?_⟩
  exact (mem_through_sums_iff M W e he z).2 ⟨B, hB, heB, f, hf, hsum⟩

theorem realization_core {M : Matroid E} {W : E → Set G} (hb : Bad M W)
    {J X : AddSubgroup G} (hj : Actual M W J) (h : ¬ X ≤ J) :
    ∃ z ∈ core J (sums M W), z ∉ core X (sums M W) := by
  obtain ⟨e, he, rfl⟩ := hj
  obtain ⟨z, hz, x, hx, hzx⟩ := saturation_realization M W hb.sat e he X h
  exact ⟨z, through_subset_core hb he hz, fun hcore => hzx (hcore x hx)⟩

theorem exists_actual {M : Matroid E} {W : E → Set G} (hb : Bad M W) :
    ∃ J, Actual M W J := by
  have : M.RankPos := rankPos_of_bad hb
  obtain ⟨e, he⟩ := M.exists_isNonloop
  exact ⟨periods (W e), e, he, rfl⟩

theorem exists_actual_not_ge {M : Matroid E} {W : E → Set G} (hb : Bad M W)
    {X : AddSubgroup G} (hX : X ≠ ⊥) : ∃ J, Actual M W J ∧ ¬ X ≤ J := by
  classical
  by_contra hnone
  apply hX
  apply le_antisymm _ bot_le
  intro x hx
  have hxperiod : ∀ e, M.IsNonloop e → x ∈ periods (W e) := by
    intro e he
    have hle : X ≤ periods (W e) := by
      by_contra hn
      exact hnone ⟨periods (W e), ⟨e, he, rfl⟩, hn⟩
    exact hle hx
  have hxzero := common_period_eq_zero M W (by simp [hb.rank_eq]) hb.aper x hxperiod
  simp [hxzero]

end SS3
