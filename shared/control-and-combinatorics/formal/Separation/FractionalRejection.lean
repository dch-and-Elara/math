import Separation.NoiseMoment

namespace Journal.Gaussian.Separation

open Filter Set Threshold
open scoped BigOperators Topology

variable {ι : Type*} {d : ℕ}

/-- Every finite set of limiting centres in an open unit ball has weight at most one. -/
def ballWeightBound (e : ι → Signal d) (w : ι → ℝ) (a : ℝ) : Prop :=
  ∀ (y : Signal d) (S : Finset ι), (∀ j ∈ S, dist y (a • e j) < 1) → ∑ j ∈ S, w j ≤ 1

open scoped Classical in
theorem ballWeightBound_of_openBalls [Fintype ι] {e : ι → Signal d} {w : ι → ℝ} {a : ℝ}
    (hw : ∀ j, 0 ≤ w j)
    (hballs : ∀ y : Signal d, ∑ j ∈ Finset.univ.filter (fun j => dist y (a • e j) < 1), w j ≤ 1) :
    ballWeightBound e w a := by
  intro y S hS
  exact (Finset.sum_le_sum_of_subset_of_nonneg
    (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ j, hS j hj⟩)
    (fun j _ _ => hw j)).trans (hballs y)

theorem noOpenUnitBall_of_overweight {e : ι → Signal d} {w : ι → ℝ} {a : ℝ}
    (hballs : ballWeightBound e w a) {S : Finset ι} (hS : 1 < ∑ j ∈ S, w j) : noOpenUnitBall e S a := by
  intro y
  by_contra! hc
  exact (not_lt_of_ge (hballs y S hc)) hS

/-- A possible greedy rejection has an overweight list consisting of the sent
label and candidates no farther from the observation than the sent label. -/
def weightedRejectionNoise (e : ι → Signal d) (w : ι → ℝ) (i : ι) (H : ℝ) : Set (Signal d) :=
  {x | ∃ S : Finset ι, i ∈ S ∧ 1 < ∑ j ∈ S, w j ∧ x ∈ nearerNoise e i S H}

theorem mem_weightedRejectionNoise_of_earlier [DecidableEq ι]
    {e : ι → Signal d} {w : ι → ℝ} {i : ι} {H : ℝ} {x : Signal d} (earlier : Finset ι)
    (hne : x ∈ nearerNoise e i earlier H) (hw : 1 < ∑ j ∈ insert i earlier, w j) :
    x ∈ weightedRejectionNoise e w i H := by
  refine ⟨insert i earlier, Finset.mem_insert_self _ _, hw, ?_⟩
  intro j hj
  rcases Finset.mem_insert.mp hj with rfl | hj
  · exact le_rfl
  · exact hne j hj

noncomputable def rejectionSubsets [Fintype ι] (w : ι → ℝ) (i : ι) : Finset (Finset ι) := by
  classical
  exact Finset.univ.powerset.filter (fun S => i ∈ S ∧ 1 < ∑ j ∈ S, w j)

theorem weightedRejectionNoise_eq_union [Fintype ι] (e : ι → Signal d) (w : ι → ℝ) (i : ι) (H : ℝ) :
    weightedRejectionNoise e w i H = ⋃ S ∈ rejectionSubsets w i, nearerNoise e i S H := by
  classical
  ext x
  constructor
  · rintro ⟨S, hi, hw, hx⟩
    exact mem_iUnion₂.mpr ⟨S,
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hi, hw⟩, hx⟩
  · intro hx
    obtain ⟨S, hS, hne⟩ := mem_iUnion₂.mp hx
    have hw := (Finset.mem_filter.mp hS).2
    exact ⟨S, hw.1, hw.2, hne⟩

theorem isClosed_weightedRejectionNoise [Fintype ι] (e : ι → Signal d) (w : ι → ℝ) (i : ι) (H : ℝ) :
    IsClosed (weightedRejectionNoise e w i H) := by
  rw [weightedRejectionNoise_eq_union]
  exact isClosed_biUnion_finset fun S _ => isClosed_nearerNoise e i S H

theorem weightedRejection_noiseMoment_limit [Fintype ι] {e : ι → Signal d} {w : ι → ℝ}
    {i : ι} {σ : ℝ} (hσ : 1 / 2 < σ) (hu : ∀ j, ‖e j‖ = 1)
    (hballs : ballWeightBound e w (signalRadius σ)) (z : ℝ) :
    Tendsto (fun R => noiseMoment (height σ R z) (weightedRejectionNoise e w i (height σ R z)) / tariff R)
      atTop (𝓝 0) := by
  classical
  apply finite_rejection_noiseMoment_limit (i := i) hσ hu z (rejectionSubsets w i)
  · intro S hS
    exact noOpenUnitBall_of_overweight hballs (Finset.mem_filter.mp hS).2.2
  · filter_upwards with R
    rw [weightedRejectionNoise_eq_union]

theorem weightedRejection_noiseMoment_cheapLimit [Fintype ι] {e : ι → Signal d} {w : ι → ℝ}
    {i : ι} {σ : ℝ} (hσ : 1 / 2 < σ) (hu : ∀ j, ‖e j‖ = 1)
    (hballs : ballWeightBound e w (signalRadius σ)) (z : ℝ) :
    Tendsto (fun t => noiseMoment (height σ (observationScale t) z)
      (weightedRejectionNoise e w i (height σ (observationScale t) z)) / t) cheapLimit (𝓝 0) := by
  let A : ℝ → Set (Signal d) := fun R => weightedRejectionNoise e w i (height σ R z)
  have h := weightedRejection_noiseMoment_limit (i := i) hσ hu hballs z
  exact noiseMoment_cheapLimit_of_scale σ z A h

end Journal.Gaussian.Separation
