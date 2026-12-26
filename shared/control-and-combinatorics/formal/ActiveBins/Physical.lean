import ActiveBins.Basic
import BinTail.Active

namespace Journal.ActiveBins

open Journal.Gaussian Journal.Comparison Journal.QuantumGeometry Journal.SectorEffort
open Journal.SourceBins Filter MeasureTheory Set

noncomputable section

variable {d : ℕ} {s ρ σ η ε t ζ : ℝ}

/-- The mark omitted by the full-source probability test in one fine cell. -/
def omittedMark (F : FineSectors d s ρ σ η ε t ζ) (κ : ℝ) (i : F.Index) : Set (SenderMark d) :=
  F.mark i \ Prod.fst ⁻¹' (⋃ j, activeSet F κ i j)

variable (F : FineSectors d s ρ σ η ε t ζ) (κ : ℝ) (i : F.Index)

theorem omittedMark_measurable : MeasurableSet (omittedMark F κ i) :=
  (F.mark_measurable i).diff ((activeUnion_measurable F κ i).preimage measurable_fst)

/-- Inside the fine cell, restricting to active bins agrees with restricting to
all source-probability-kept bins. The mark itself witnesses activity. -/
theorem mem_activeUnion_iff_mem_keptSource {m : SenderMark d} (hm : m ∈ F.mark i) :
    m.1 ∈ (⋃ j, activeSet F κ i j) ↔
      m.1 ∈ keptSource (sourceLaw d σ) (unitDirection (F.center i))
        (sourceBandRadius σ t) (t ^ ζ) (discardThreshold σ t κ) := by
  constructor
  · intro hx
    obtain ⟨j, hj⟩ := mem_iUnion.mp hx
    exact mem_iUnion₂.mpr ⟨j.val, mem_keptIndices.mpr j.property.1, hj⟩
  · intro hx
    obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.mp hx
    exact mem_iUnion.mpr ⟨⟨j, mem_keptIndices.mp hj, ⟨m, hm, hxj⟩⟩, hxj⟩

theorem mark_subset_projectionBand (hσ : 1 / 2 < σ) (hε : ε < 1 / 8) :
    F.mark i ⊆ Prod.fst ⁻¹' projectionBand (unitDirection (F.center i)) (sourceBandRadius σ t) := by
  intro m hm
  have hx : ‖m.1‖ ≤ (signalRadius σ / 2 + ε) * observationScale t :=
    (F.mark_subset_retained i hm).2.2.1
  have hR : 0 ≤ observationScale t := Real.sqrt_nonneg _
  apply mem_projectionBand_iff.mpr
  calc
    _ ≤ ‖unitDirection (F.center i)‖ * ‖m.1‖ := abs_real_inner_le_norm _ _
    _ = ‖m.1‖ := by rw [norm_unitDirection (F.center_norm_pos i), one_mul]
    _ ≤ _ := hx.trans (mul_le_mul_of_nonneg_right (by linarith [signalRadius_gt_two hσ]) hR)

/-- The full-source probability test loses at most the per-cell asymptotic
budget under the actual transcript law, uniformly in the policy. -/
theorem eventually_omittedMark_actual_mass_le (d : ℕ) (σ κ : ℝ) {ζ : ℝ}
    (hσ : 1 / 2 < σ) (hζ : 0 < ζ) :
    ∀ᶠ t in cheapLimit, ∀ (s ρ η ε : ℝ) (F : FineSectors d s ρ σ η ε t ζ)
      (i : F.Index) (p : NonSignalingPolicy d), ε < 1 / 8 →
      (actualLaw σ p).real (senderMark ⁻¹' omittedMark F κ i) ≤ rareMassScale σ t * t ^ (κ - 2 * ζ) := by
  have hC : 0 ≤ signalRadius σ + 2 := by linarith [signalRadius_gt_two hσ]
  have ht : ∀ᶠ t in cheapLimit, 0 < t :=
    eventually_cheapLimit_iff.mpr ⟨1, zero_lt_one, fun _ ht _ => ht⟩
  filter_upwards [ht, eventually_discardThreshold_pos σ κ,
    eventually_binCount_mul_threshold_le σ (signalRadius σ + 2) ζ κ hC hζ] with t ht hq hbudget
  intro s ρ η ε F i p hε
  let e := unitDirection (F.center i)
  let L := sourceBandRadius σ t
  let w := t ^ ζ
  let Q := keptSource (sourceLaw d σ) e L w (discardThreshold σ t κ)
  have hset : omittedMark F κ i =
      (F.mark i ∩ Prod.fst ⁻¹' projectionBand e L) \ (F.mark i ∩ Prod.fst ⁻¹' Q) := by
    ext m
    constructor
    · intro hm
      refine ⟨⟨hm.1, mark_subset_projectionBand F i hσ hε hm.1⟩, fun hk => hm.2 ?_⟩
      exact (mem_activeUnion_iff_mem_keptSource F κ i hm.1).mpr hk.2
    · intro hm
      have hmark : m ∈ F.mark i := hm.1.1
      exact ⟨hmark, fun hx => hm.2 ⟨hmark, (mem_activeUnion_iff_mem_keptSource F κ i hmark).mp hx⟩⟩
  rw [hset]
  exact (actual_sender_event_loss_le σ p e L (Real.rpow_pos_of_pos ht ζ) hq.le
    (F.mark_measurable i)).trans hbudget

/-- The union of the full active bins satisfies the source-mass hypothesis
used by the matrix loss bound, uniformly in the fine cells and probability threshold. -/
theorem eventually_activeUnion_log_mass_le (d : ℕ) {σ δ ζ : ℝ}
    (hσ : 1 / 2 < σ) (hδ : 0 < δ) (hζ : 0 < ζ) :
    ∃ ε₀ > (0 : ℝ), ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ᶠ t in cheapLimit,
      ∀ (s ρ η κ : ℝ) (F : FineSectors d s ρ σ η ε t ζ) (i : F.Index),
        Real.log ((sourceLaw d σ).real (⋃ j, activeSet F κ i j) / rareMassScale σ t) ≤
          δ * observationScale t ^ 2 := by
  obtain ⟨ε₀, hε₀, hlog⟩ := BinTail.eventually_log_sourceMass_retained_cell d hσ hδ hζ
  refine ⟨ε₀, hε₀, fun ε hε hεsmall => ?_⟩
  filter_upwards [hlog ε hε hεsmall] with t hlog
  intro s ρ η κ F i
  let e := unitDirection (F.center i)
  let L := sourceBandRadius σ t
  let J : Finset (BinIndex L (t ^ ζ)) :=
    Finset.univ.image (fun j : ActiveIndex F κ i => j.val)
  have hUnion : (⋃ j : ↑J, sourceBin e L (t ^ ζ) j.val) = ⋃ j, activeSet F κ i j := by
    ext x
    constructor
    · intro hx
      obtain ⟨j, hj⟩ := mem_iUnion.mp hx
      obtain ⟨k, _, hk⟩ := Finset.mem_image.mp j.property
      refine mem_iUnion.mpr ⟨k, ?_⟩
      change x ∈ sourceBin e L (t ^ ζ) k.val
      rwa [hk]
    · intro hx
      obtain ⟨k, hk⟩ := mem_iUnion.mp hx
      have hk' : k.val ∈ J := Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩
      exact mem_iUnion.mpr ⟨⟨k.val, hk'⟩, hk⟩
  have he : ‖e‖ = 1 := norm_unitDirection (F.center_norm_pos i)
  have hcenter : F.center i = ‖F.center i‖ • e := by
    simp only [e, unitDirection, smul_smul, mul_inv_cancel₀ (F.center_norm_pos i).ne', one_smul]
  rw [← hUnion]
  refine hlog η L (t ^ (2 * ζ)) _ (F.bins i.1) i.2 e J
    (fun _ hq => hq.1) he hcenter ?_
  intro j hj
  obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hj
  obtain ⟨m, hm, hmx⟩ := activeSet_has_mark F κ i k
  let q : Transcript d := ((m.1, 0), (m.2, 0))
  have hq : q ∈ F.event i := by
    rw [F.event_eq_preimage_mark]
    exact hm
  refine ⟨q, hq.1, ?_, hq.2⟩
  rw [← hk]
  exact hmx

end

end Journal.ActiveBins