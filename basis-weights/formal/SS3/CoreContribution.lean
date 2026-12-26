import SS3.Count
import SS3.Local
import Mathlib.Algebra.Group.Pointwise.Set.BigOperators

open Set Journal.Weights
open scoped Pointwise

namespace SS3

variable {E G : Type*} [AddCommGroup G]

private theorem periods_le_weight_sum (W : E → Set G) (B : Finset E) {e : E}
    (he : e ∈ B) : periods (W e) ≤ periods (∑ i ∈ B, W i) := by
  classical
  rw [← Finset.add_sum_erase B W he]
  let T : Set G := ∑ i ∈ B.erase e, W i
  have htranslate (a : G) (ha : a ∈ periods (W e)) :
      ∀ z ∈ W e + T, z + a ∈ W e + T := by
    rintro _ ⟨w, hw, t, ht, rfl⟩
    rw [add_right_comm w t a]
    exact Set.add_mem_add ((mem_periods.1 ha w).2 hw) ht
  intro a ha
  refine mem_periods.2 fun z => ⟨fun hz => ?_, htranslate a ha z⟩
  simpa only [add_assoc, add_neg_cancel, add_zero] using
    htranslate (-a) ((periods (W e)).neg_mem ha) (z + a) hz

private theorem base_core_of_le_sum_periods {M : Matroid E} {W : E → Set G} {B : Finset E}
    (hB : M.IsBase (B : Set E)) {f : E → G} (hf : ∀ e ∈ B, f e ∈ W e)
    {L : AddSubgroup G} (hL : L ≤ periods (∑ i ∈ B, W i)) :
    (∑ i ∈ B, f i) ∈ core L (sums M W) := by
  have hsub : (∑ i ∈ B, W i) ⊆ sums M W := by
    intro z hz
    obtain ⟨w, hw, hsum⟩ := (Set.mem_finsetSum B W z).1 hz
    exact ⟨B, hB, w, fun i hi => hw hi, hsum⟩
  exact subset_core hsub hL (Set.finsetSum_mem_finsetSum B W f hf)

/-- The join of two subgroups of local periods covers the corresponding base sum. -/
theorem base_period_core_of_le {M : Matroid E} {W : E → Set G} {B : Finset E}
    (hB : M.IsBase (B : Set E)) {f : E → G} (hf : ∀ e ∈ B, f e ∈ W e)
    {e d : E} (he : e ∈ B) (hd : d ∈ B) {A C L : AddSubgroup G}
    (hA : A ≤ periods (W e)) (hC : C ≤ periods (W d)) (hL : L ≤ A ⊔ C) :
    (∑ i ∈ B, f i) ∈ core L (sums M W) :=
  base_core_of_le_sum_periods hB hf
    (hL.trans (sup_le (hA.trans (periods_le_weight_sum W B he))
      (hC.trans (periods_le_weight_sum W B hd))))

theorem base_period_core {M : Matroid E} {W : E → Set G} {B : Finset E}
    (hB : M.IsBase (B : Set E)) {f : E → G} (hf : ∀ e ∈ B, f e ∈ W e)
    {e d : E} (he : e ∈ B) (hd : d ∈ B) :
    (∑ i ∈ B, f i) ∈ core (periods (W e) ⊔ periods (W d)) (sums M W) :=
  base_period_core_of_le hB hf he hd le_rfl le_rfl le_rfl

theorem base_period_core_three {M : Matroid E} {W : E → Set G} {B : Finset E}
    (hB : M.IsBase (B : Set E)) {f : E → G} (hf : ∀ e ∈ B, f e ∈ W e)
    {e d k : E} (he : e ∈ B) (hd : d ∈ B) (hk : k ∈ B) :
    (∑ i ∈ B, f i) ∈ core ((periods (W e) ⊔ periods (W d)) ⊔ periods (W k)) (sums M W) :=
  base_core_of_le_sum_periods hB hf
    (sup_le (sup_le (periods_le_weight_sum W B he) (periods_le_weight_sum W B hd))
      (periods_le_weight_sum W B hk))

/-- Saturation realizes a point outside the `L`-core by a base containing `e`. -/
theorem saturation_realization_basis (M : Matroid E) (W : E → Set G) (hs : Saturated M W)
    (e : E) (he : M.IsNonloop e) (L : AddSubgroup G) (hL : ¬ L ≤ periods (W e)) :
    ∃ B : Finset E, M.IsBase (B : Set E) ∧ e ∈ B ∧
      ∃ f : E → G, (∀ i ∈ B, f i ∈ W i) ∧ (∑ i ∈ B, f i) ∉ core L (sums M W) := by
  obtain ⟨z, hz, a, ha, hza⟩ := saturation_realization M W hs e he L hL
  obtain ⟨B, hB, heB, f, hf, rfl⟩ := (mem_through_sums_iff M W e he z).1 hz
  exact ⟨B, hB, heB, f, hf, fun hcore => hza (hcore a ha)⟩

end SS3
