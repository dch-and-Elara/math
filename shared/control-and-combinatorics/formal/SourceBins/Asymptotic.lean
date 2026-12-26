import SourceBins.Trimming
import RateBridge.Asymptotics

namespace Journal.SourceBins

open Journal.Gaussian Journal.Comparison Journal.RateBridge MeasureTheory Filter
open scoped Topology

variable {d : ℕ}

private theorem eventually_pos_t : ∀ᶠ t in cheapLimit, 0 < t :=
  eventually_cheapLimit_iff.mpr ⟨1, zero_lt_one, fun _ ht _ => ht⟩

/-- The logarithmic observation scale fits into a spare factor of `t⁻ζ`
in the cardinality estimate, including the endpoint bin. -/
theorem eventually_projection_binCount_le (C ζ : ℝ) (hC : 0 ≤ C) (hζ : 0 < ζ) :
    ∀ᶠ t in cheapLimit, (binCount (C * observationScale t) (t ^ ζ) : ℝ) ≤ t ^ (-(2 * ζ)) := by
  have hw : Tendsto (fun t : ℝ => t ^ ζ) cheapLimit (𝓝 0) := by
    simpa only [pow_zero, mul_one] using rpow_mul_observationScale_pow_tendsto hζ 0
  have hwR : Tendsto (fun t : ℝ => t ^ ζ * observationScale t) cheapLimit (𝓝 0) := by
    simpa only [pow_one] using rpow_mul_observationScale_pow_tendsto hζ 1
  have hlim : Tendsto (fun t : ℝ => (2 * C) * (t ^ ζ * observationScale t) + (t ^ ζ) ^ 2)
      cheapLimit (𝓝 0) := by simpa using (hwR.const_mul (2 * C)).add (hw.pow 2)
  filter_upwards [eventually_pos_t, (tendsto_order.mp hlim).2 1 zero_lt_one] with t ht hs
  let R := observationScale t
  let w := t ^ ζ
  have hw₀ : 0 < w := Real.rpow_pos_of_pos ht _
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  have hsmall : (2 * C) * (w * R) + w ^ 2 ≤ 1 := hs.le
  have hcount : (binCount (C * R) w : ℝ) ≤ 2 * (C * R) / w + 1 :=
    binCount_le _ _ (mul_nonneg hC hR) hw₀
  have hscaled : (binCount (C * R) w : ℝ) * w ^ 2 ≤ 1 := by
    calc
      _ ≤ (2 * (C * R) / w + 1) * w ^ 2 := mul_le_mul_of_nonneg_right hcount (sq_nonneg _)
      _ = (2 * C) * (w * R) + w ^ 2 := by field_simp [hw₀.ne']
      _ ≤ _ := hsmall
  have heq : t ^ (-(2 * ζ)) * w ^ 2 = 1 := by
    have hw₂ : t ^ (2 * ζ) = w ^ 2 := by
      rw [show 2 * ζ = ζ + ζ by ring, Real.rpow_add ht]
      exact (pow_two w).symm
    rw [Real.rpow_neg ht.le, hw₂, inv_mul_cancel₀ (pow_ne_zero _ hw₀.ne')]
  exact (mul_le_mul_iff_of_pos_right (sq_pos_of_pos hw₀)).mp (hscaled.trans_eq heq.symm)

noncomputable def discardThreshold (σ t κ : ℝ) : ℝ := rareMassScale σ t * t ^ κ

theorem eventually_keptIndices_card_le (σ C ζ κ : ℝ) (hC : 0 ≤ C) (hζ : 0 < ζ) :
    ∀ᶠ t in cheapLimit, ∀ e : Signal d,
      ((keptIndices (sourceLaw d σ) e (C * observationScale t) (t ^ ζ) (discardThreshold σ t κ)).card : ℝ) ≤
        t ^ (-(2 * ζ)) := by
  filter_upwards [eventually_projection_binCount_le C ζ hC hζ] with t ht
  intro e
  have hc := (Finset.card_le_univ
    (keptIndices (sourceLaw d σ) e (C * observationScale t) (t ^ ζ) (discardThreshold σ t κ))).trans_eq
      (Fintype.card_fin _)
  exact (Nat.cast_le.mpr hc).trans ht

theorem eventually_discardThreshold_pos (σ κ : ℝ) : ∀ᶠ t in cheapLimit, 0 < discardThreshold σ t κ := by
  filter_upwards [eventually_pos_t, rareMassScale_eventually_pos σ] with t ht hp
  exact mul_pos hp (Real.rpow_pos_of_pos ht _)

theorem eventually_binCount_mul_threshold_le (σ C ζ κ : ℝ) (hC : 0 ≤ C) (hζ : 0 < ζ) :
    ∀ᶠ t in cheapLimit,
      (binCount (C * observationScale t) (t ^ ζ) : ℝ) * discardThreshold σ t κ ≤
        rareMassScale σ t * t ^ (κ - 2 * ζ) := by
  filter_upwards [eventually_pos_t, eventually_projection_binCount_le C ζ hC hζ,
    eventually_discardThreshold_pos σ κ] with t ht hc hp
  calc
    _ ≤ t ^ (-(2 * ζ)) * discardThreshold σ t κ := mul_le_mul_of_nonneg_right hc hp.le
    _ = rareMassScale σ t * t ^ (κ - 2 * ζ) := by
      unfold discardThreshold
      rw [mul_left_comm, ← Real.rpow_add ht]
      have he : -(2 * ζ) + κ = κ - 2 * ζ := by ring
      rw [he]

/-- At the specified scale the full source loss, and the loss inside any
sender event, are bounded by the same rare-mass budget. -/
theorem eventually_sourceBin_losses (d : ℕ) (σ C ζ κ : ℝ) (hC : 0 ≤ C) (hζ : 0 < ζ) :
    ∀ᶠ t in cheapLimit, ∀ e : Signal d,
      let L := C * observationScale t
      let w := t ^ ζ
      let q := discardThreshold σ t κ
      let ν := sourceLaw d σ
      ν.real (projectionBand e L \ keptSource ν e L w q) ≤ rareMassScale σ t * t ^ (κ - 2 * ζ) ∧
      ∀ (p : NonSignalingPolicy d) (A : Set (SenderMark d)),
        (senderLaw σ p).real ((A ∩ Prod.fst ⁻¹' projectionBand e L) \
          (A ∩ Prod.fst ⁻¹' keptSource ν e L w q)) ≤ rareMassScale σ t * t ^ (κ - 2 * ζ) := by
  filter_upwards [eventually_pos_t, eventually_discardThreshold_pos σ κ,
    eventually_binCount_mul_threshold_le σ C ζ κ hC hζ] with t ht hp hb
  intro e
  have hw := Real.rpow_pos_of_pos ht ζ
  exact ⟨(source_loss_le (sourceLaw d σ) e _ hw hp.le).trans hb,
    fun p A => (sender_event_loss_le σ p e _ hw hp.le A).trans hb⟩

/-- For a measurable sender event the retained mass is the sum of its bin
masses. The residual term charges only the source mass removed by bin trimming. -/
theorem eventually_sender_mass_le_kept_bins (d : ℕ) (σ C ζ κ : ℝ) (hC : 0 ≤ C) (hζ : 0 < ζ) :
    ∀ᶠ t in cheapLimit, ∀ (e : Signal d) (p : NonSignalingPolicy d) {A : Set (SenderMark d)},
      MeasurableSet A →
      let L := C * observationScale t
      let w := t ^ ζ
      let q := discardThreshold σ t κ
      let ν := sourceLaw d σ
      (senderLaw σ p).real (A ∩ Prod.fst ⁻¹' projectionBand e L) ≤
        (∑ i ∈ keptIndices ν e L w q, (senderLaw σ p).real (A ∩ Prod.fst ⁻¹' sourceBin e L w i)) +
          rareMassScale σ t * t ^ (κ - 2 * ζ) := by
  filter_upwards [eventually_pos_t, eventually_sourceBin_losses d σ C ζ κ hC hζ] with t ht htrim
  intro e p A hA
  let L := C * observationScale t
  let w := t ^ ζ
  let q := discardThreshold σ t κ
  let ν := sourceLaw d σ
  let μ := senderLaw σ p
  have hd := (htrim e).2 p A
  have h := (le_measureReal_sdiff (μ := μ) (s₁ := A ∩ Prod.fst ⁻¹' projectionBand e L)
    (s₂ := A ∩ Prod.fst ⁻¹' keptSource ν e L w q)).trans hd
  have he := sender_kept_mass_eq_sum σ p e L (Real.rpow_pos_of_pos ht ζ) q hA
  rw [he] at h
  exact sub_le_iff_le_add'.mp h

#print axioms eventually_projection_binCount_le
#print axioms eventually_keptIndices_card_le
#print axioms eventually_binCount_mul_threshold_le
#print axioms eventually_sourceBin_losses
#print axioms eventually_sender_mass_le_kept_bins

end Journal.SourceBins
