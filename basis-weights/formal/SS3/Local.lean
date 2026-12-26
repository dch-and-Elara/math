import SS3.Contract
import SS3.Reduction

open Set Journal.Weights
open scoped Matroid Pointwise

namespace SS3

variable {E G : Type*} [AddCommGroup G]

private theorem mem_periods_of_two_translates {S : Set G} {h : G}
    (hpos : ∀ x ∈ S, x + h ∈ S) (hneg : ∀ x ∈ S, x + -h ∈ S) : h ∈ periods S := by
  refine mem_periods.2 fun x => ⟨fun hx => ?_, hpos x⟩
  simpa only [add_assoc, add_neg_cancel, add_zero] using hneg (x + h) hx

private theorem periods_left_le_add (A B : Set G) : periods A ≤ periods (A + B) := by
  intro h hh
  have htranslate (t : G) (ht : t ∈ periods A) : ∀ x ∈ A + B, x + t ∈ A + B := by
    intro x hx
    obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_add.1 hx
    rw [add_right_comm a b t]
    exact Set.add_mem_add ((mem_periods.1 ht a).2 ha) hb
  exact mem_periods_of_two_translates (htranslate h hh) (htranslate (-h) ((periods A).neg_mem hh))

private theorem le_local_periods_of_translate_through (M : Matroid E) (W : E → Set G)
    (hs : Saturated M W) (e : E) (he : M.IsNonloop e) (H : AddSubgroup G)
    (hclosed : ∀ z ∈ W e + sums (M ／ ({e} : Set E)) W, ∀ h ∈ H, z + h ∈ sums M W) :
    H ≤ periods (W e) := by
  intro h hh
  have htranslate (t : G) (ht : t ∈ H) : ∀ a ∈ W e, a + t ∈ W e := by
    intro a ha
    apply (saturated_mem_iff M W hs e he (a + t)).2
    intro c hc
    rw [add_right_comm a t c]
    exact hclosed (a + c) (Set.add_mem_add ha hc) t ht
  exact mem_periods_of_two_translates (htranslate h hh) (htranslate (-h) (H.neg_mem hh))

theorem through_periods (M : Matroid E) (W : E → Set G) (hs : Saturated M W)
    (e : E) (he : M.IsNonloop e) :
    periods (W e + sums (M ／ ({e} : Set E)) W) = periods (W e) := by
  apply le_antisymm _ (periods_left_le_add _ _)
  apply le_local_periods_of_translate_through M W hs e he
  intro z hz h hh
  exact through_subset_sums M W e he ((mem_periods.1 hh z).2 hz)

theorem aperiodic_project_right (A B : Set G) : Aperiodic ((periodQuotient (A + B)) '' B) := by
  let q := periodQuotient (A + B)
  have hab : Aperiodic (q '' B + q '' A) := by
    rw [add_comm (q '' B) (q '' A), ← Set.image_add]
    exact aperiodic_image_periodQuotient (A + B)
  intro h hh
  exact hab h (periods_left_le_add (q '' B) (q '' A) hh)

/-- A subgroup outside the local periods moves some sum through `e` outside the full sumset. -/
theorem saturation_realization (M : Matroid E) (W : E → Set G) (hs : Saturated M W)
    (e : E) (he : M.IsNonloop e) (H : AddSubgroup G) (hH : ¬ H ≤ periods (W e)) :
    ∃ z ∈ W e + sums (M ／ ({e} : Set E)) W, ∃ h ∈ H, z + h ∉ sums M W := by
  classical
  by_contra hnone
  apply hH
  apply le_local_periods_of_translate_through M W hs e he
  intro z hz h hh
  by_contra hbad
  exact hnone ⟨z, hz, h, hh, hbad⟩

theorem common_period_eq_zero (M : Matroid E) (W : E → Set G) (hr : 0 < rank M)
    (ha : Aperiodic (sums M W)) :
    ∀ h : G, (∀ e, M.IsNonloop e → h ∈ periods (W e)) → h = 0 := by
  have : M.RankPos := (Matroid.rankPos_iff M).2 fun hB => by
    simp [rank, ← hB.encard_eq_eRank] at hr
  have htranslate (t : G) (ht : ∀ e, M.IsNonloop e → t ∈ periods (W e)) :
      ∀ z ∈ sums M W, z + t ∈ sums M W := by
    intro z hz
    obtain ⟨B, hB, f, hf, hsum⟩ := hz
    obtain ⟨e, heB⟩ := hB.nonempty
    have he := hB.indep.isNonloop_of_mem heB
    have hthrough := (mem_through_sums_iff M W e he z).2 ⟨B, hB, heB, f, hf, hsum⟩
    have ht' := periods_left_le_add (W e) (sums (M ／ ({e} : Set E)) W) (ht e he)
    exact through_subset_sums M W e he ((mem_periods.1 ht' z).2 hthrough)
  intro h hh
  exact ha h (mem_periods_of_two_translates (htranslate h hh)
    (htranslate (-h) fun e he => (periods (W e)).neg_mem (hh e he)))

end SS3
