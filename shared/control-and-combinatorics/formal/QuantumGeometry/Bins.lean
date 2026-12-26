import QuantumGeometry.Sectors
import QuantumBins.Actual

namespace Journal.QuantumGeometry

open Journal.Gaussian Journal.Gaussian.Threshold Journal.Profitable Journal.QuantumBins Journal.SectorGrid
open Journal.SignalGrid (gridConstant)
open MeasureTheory Metric Set Filter
open scoped Topology

noncomputable section

variable {d : ℕ}

/-- The actual retained transcript portion assigned to one coarse sector. -/
def sectorEvent {g ρ : ℝ} (C : Sectors d g ρ) (i : Fin C.count) (σ η ε t : ℝ) :
    Set (Transcript d) :=
  retainedEvent d σ η ε t ∩ scaledSender t ⁻¹' C.cell i

theorem sectorEvent_measurable {g ρ : ℝ} (C : Sectors d g ρ) (i : Fin C.count)
    (σ η ε t : ℝ) : MeasurableSet (sectorEvent C i σ η ε t) :=
  (retainedEvent_measurable d σ η ε t).inter ((C.measurable i).preimage (scaledSender_measurable d t))

theorem sectorEvent_subset {g ρ : ℝ} (C : Sectors d g ρ) (i : Fin C.count)
    (σ η ε t : ℝ) : sectorEvent C i σ η ε t ⊆ retainedEvent d σ η ε t :=
  inter_subset_left

theorem bin_center_dist_le {A : Set (Transcript d)} {w s : ℝ}
    (B : Bins A w s) (k : Fin B.count) {u : Signal d} (hu : u ∈ B.cell k) :
    dist u (B.center k) ≤ gridConstant d * w :=
  B.diameter_le k u hu (B.center k) (B.representative_mem k).2

theorem bin_center_mem_sector {σ η ε t g ρ w s : ℝ} {C : Sectors d g ρ} {i : Fin C.count}
    (B : Bins (sectorEvent C i σ η ε t) w s) (k : Fin B.count) :
    (observationScale t)⁻¹ • B.center k ∈ C.cell i :=
  (B.representative_mem k).1.2

/-- Uniform fine-bin error smaller than both the likelihood budget and the
readout gap. This applies to the physical mesh t^ζ of QuantumBins.Actual. -/
theorem eventually_bin_width_le {σ D g ζ : ℝ} (d : ℕ)
    (hm : 0 < observationMargin σ D) (hg : 0 < g) (hζ : 0 < ζ) :
    ∀ᶠ t in cheapLimit, 0 < observationScale t ∧
      gridConstant d * t ^ ζ ≤ min (observationMargin σ D) (g / 8) * observationScale t := by
  have ht : Tendsto (fun t : ℝ => t) cheapLimit (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hpow : Tendsto (fun t : ℝ => t ^ ζ) cheapLimit (𝓝 0) := by
    simpa only [Real.zero_rpow hζ.ne', Function.comp_def] using
      (Real.continuousAt_rpow_const 0 ζ (Or.inr hζ.le)).tendsto.comp ht
  have hw := hpow.const_mul (gridConstant d)
  rw [mul_zero] at hw
  let m := min (observationMargin σ D) (g / 8)
  have hm' : 0 < m := lt_min hm (div_pos hg (by norm_num))
  filter_upwards [hw.eventually (gt_mem_nhds hm'),
    observationScale_tendsto.eventually (eventually_ge_atTop (1 : ℝ))] with t hsmall hR
  exact ⟨zero_lt_one.trans_le hR,
    hsmall.le.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hR hm'.le)⟩

/-- Select an observation center for all fine bins of one sector. The center
bounds use the same physical radius as the full observation-ball bounds. -/
theorem sector_bins_observation_ball {σ D η ε t g ρ w s : ℝ}
    (hσ : 1 / 2 < σ) (hD : 0 < D) (hgap : signalRadius σ * D < 2)
    (hR : 0 < observationScale t) (C : Sectors d g ρ) (hρ : ρ ≤ observationMargin σ D)
    (i : Fin C.count) (B : Bins (sectorEvent C i σ η ε t) w s)
    (hw : gridConstant d * w ≤ observationMargin σ D * observationScale t) :
    ∃ c : Signal d, (observationScale t)⁻¹ • c ∈ C.cell i ∧
      (∀ u ∈ B.region, dist u c ≤ noiseRadius σ D * observationScale t) ∧
      ∀ u ∈ B.region, ∀ y ∈ ball c (observationMargin σ D * observationScale t),
        ‖y - u‖ ≤ noiseRadius σ D * observationScale t := by
  obtain ⟨c, hc, H⟩ := sector_observation_ball hσ hD hgap hR C hρ i
  have hnear := H B.region (fun u hu => by
    obtain ⟨k, hk⟩ := mem_iUnion.1 hu
    exact ⟨B.center k, bin_center_mem_sector B k, (bin_center_dist_le B k hk).trans hw⟩)
  have hcc : c ∈ ball c (observationMargin σ D * observationScale t) :=
    mem_ball_self (mul_pos (observation_constants hσ hD hgap).1 hR)
  refine ⟨c, hc, ?_, hnear⟩
  intro u hu
  simpa only [dist_comm u c, dist_eq_norm] using hnear u hu c hcc

/-- For actual fine bins in two distinct sectors, give the midpoint test
region, the two disjoint Borel readout balls, and the binary test gaps. -/
theorem cross_sector_bin_tests {σ D η ε t g ρ w₁ w₂ s₁ s₂ : ℝ}
    (hσ : 1 / 2 < σ) (hD : 0 < D) (hgap : signalRadius σ * D < 2)
    (hR : 0 < observationScale t) (hg : 0 < g) (hε₀ : 0 ≤ ε) (hε : ε ≤ observationMargin σ D)
    (C : Sectors d g ρ) {i j : Fin C.count} (hij : i ≠ j)
    (B₁ : Bins (sectorEvent C i σ η ε t) w₁ s₁) (k₁ : Fin B₁.count)
    (B₂ : Bins (sectorEvent C j σ η ε t) w₂ s₂) (k₂ : Fin B₂.count)
    (hw₁ : gridConstant d * w₁ ≤ min (observationMargin σ D) (g / 8) * observationScale t)
    (hw₂ : gridConstant d * w₂ ≤ min (observationMargin σ D) (g / 8) * observationScale t)
    (hchord : dist (unitDirection (B₁.center k₁)) (unitDirection (B₂.center k₂)) ≤ D) :
    let R := observationScale t
    let c₁ := B₁.center k₁
    let c₂ := B₂.center k₂
    let S₁ := B₁.cell k₁
    let S₂ := B₂.cell k₂
    let m := midpoint ℝ c₁ c₂
    let U₁ := readoutBall c₁ g R
    let U₂ := readoutBall c₂ g R
    (∀ u ∈ S₁ ∪ S₂, dist u m ≤ noiseRadius σ D * R) ∧
      (∀ u ∈ S₁ ∪ S₂, ∀ y ∈ ball m (observationMargin σ D * R), ‖y - u‖ ≤ noiseRadius σ D * R) ∧
      Disjoint U₁ U₂ ∧
      (∀ u ∈ S₁, ∀ v ∈ U₁ᶜ, (g / 8 * R) ^ 2 ≤ ‖u - v‖ ^ 2) ∧
      (∀ u ∈ S₂, ∀ v ∈ U₁, (g / 8 * R) ^ 2 ≤ ‖u - v‖ ^ 2) := by
  let R := observationScale t
  let c₁ := B₁.center k₁
  let c₂ := B₂.center k₂
  let m := midpoint ℝ c₁ c₂
  let S₁ := B₁.cell k₁
  let S₂ := B₂.cell k₂
  have hbin₁ (u : Signal d) (hu : u ∈ S₁) :
      dist u c₁ ≤ min (observationMargin σ D) (g / 8) * R :=
    (bin_center_dist_le B₁ k₁ hu).trans hw₁
  have hbin₂ (u : Signal d) (hu : u ∈ S₂) :
      dist u c₂ ≤ min (observationMargin σ D) (g / 8) * R :=
    (bin_center_dist_le B₂ k₂ hu).trans hw₂
  have hconst₁ : min (observationMargin σ D) (g / 8) * R ≤ observationMargin σ D * R :=
    mul_le_mul_of_nonneg_right (min_le_left _ _) hR.le
  have hconst₂ : min (observationMargin σ D) (g / 8) * R ≤ g / 8 * R :=
    mul_le_mul_of_nonneg_right (min_le_right _ _) hR.le
  have hnear : ∀ u ∈ S₁ ∪ S₂, ∀ y ∈ ball m (observationMargin σ D * R),
      ‖y - u‖ ≤ noiseRadius σ D * R :=
    retained_midpoint_ball hσ hD hgap hR hε₀ hε
      (B₁.representative_mem k₁).1.1 (B₂.representative_mem k₂).1.1 hchord
      (fun u hu => (hbin₁ u hu).trans hconst₁) (fun u hu => (hbin₂ u hu).trans hconst₁)
  have hcentres : g * R ≤ dist c₁ c₂ :=
    sector_centres_dist_lower hR C hij (bin_center_mem_sector B₁ k₁) (bin_center_mem_sector B₂ k₂)
  have hs₁ (u : Signal d) (hu : u ∈ S₁) := (hbin₁ u hu).trans hconst₂
  have hs₂ (u : Signal d) (hu : u ∈ S₂) := (hbin₂ u hu).trans hconst₂
  have hd := (readout_balls_of_center_gap hg hR hcentres hs₁ hs₂).1
  obtain ⟨h₁, h₂⟩ := binary_readout_sq_gaps hg hR hcentres hs₁ hs₂
  refine ⟨?_, hnear, hd, h₁, h₂⟩
  intro u hu
  have hmm : m ∈ ball m (observationMargin σ D * R) :=
    mem_ball_self (mul_pos (observation_constants hσ hD hgap).1 hR)
  change dist u m ≤ noiseRadius σ D * R
  rw [dist_comm u m, dist_eq_norm]
  exact hnear u hu m hmm

#print axioms eventually_bin_width_le
#print axioms sector_bins_observation_ball
#print axioms cross_sector_bin_tests

end
end Journal.QuantumGeometry
