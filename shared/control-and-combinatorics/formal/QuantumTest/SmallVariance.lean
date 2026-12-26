import Gaussian.PhysicalMass
import Mathlib.MeasureTheory.Integral.Bochner.Set

namespace Journal.QuantumTest

open Gaussian Gaussian.Threshold Coarse Comparison MeasureTheory Filter Set Metric
open scoped Topology

noncomputable section

variable {d : ℕ}

set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

private theorem correction_small_of_pos (d : ℕ) {σ γ : ℝ} (hσ : 0 < σ) (hγ : 0 < γ) :
    CorrectionSmall d σ γ := by
  intro δ hδ
  obtain ⟨A, hA, hz⟩ := Journal.ResidualBound.zeroResidual_square_near d σ γ hγ
  obtain ⟨B, hB, hv⟩ := Journal.CentralReceiver.near_reference_receiverOffset_sq_discarded d σ γ hγ
  let η := δ / (4 * A + B + 1)
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨ν, hν, hj⟩ := Journal.OuterReceiver.near_affine_receiverOffset_sq_outer_source d hσ hγ hη
  have ht : Tendsto (fun t : ℝ => t) cheapLimit (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hν' := ht.rpow_const (p := ν) (Or.inr hν.le)
  rw [Real.zero_rpow hν.ne'] at hν'
  have hp : ∀ᶠ t in cheapLimit, 0 < t :=
    eventually_cheapLimit_iff.mpr ⟨1, zero_lt_one, fun _ hp _ => hp⟩
  filter_upwards [hp, (tendsto_order.mp ht).2 η hη, (tendsto_order.mp hν').2 (η ^ 2) (by positivity),
    hz, hv, hj] with t ht he hsm hz hv hj
  intro p hp
  have h := hj p hp
  dsimp only at h
  have hq : 0 ≤ discardedProbability σ t p := measureReal_nonneg
  have hj' := h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsm.le hq)
    (sq_nonneg _))
  obtain ⟨hz', hi⟩ := hz p hp
  have hh := reduce_correction_moments ht he.le hA hq (rareCorrection_split ht hη hp)
    hz' (hv p hp) (hi η) hj'
  rwa [show (4 * A + B + 1) * η = δ from mul_div_cancel₀ _ (by positivity)] at hh

private theorem compact_exclusion_of_pos {σ γ : ℝ} (hσ : 0 < σ) (hγ : 0 < γ)
    {F : Set (SenderMark d)} (hF : IsCompact F)
    (hbad : ∀ m ∈ F, 0 < ‖m.1‖ ∧ 0 < ‖m.2‖ ∧ ‖m.2‖ < criticalHeight σ ‖m.1‖) :
    ∃ v > (0 : ℝ), ∀ᶠ t in cheapLimit, ∀ p : NonSignalingPolicy d, NearGain σ γ t p →
      (actualLaw σ p).real (rarePairEvent σ t F) ≤ discardedProbability σ t p * t ^ v := by
  obtain ⟨K, hK, h⟩ := near_localization d σ γ hγ
  obtain ⟨v, hv, a₀, ha, b₀, hb, hex⟩ :=
    Journal.Exclusion.eventually_compact_discarded_mass_le σ (1 / 4) K
      (rareSlope σ ^ 2 + 1) hσ (by norm_num) hK.le (by positivity) hF hbad
  refine ⟨v, hv, ?_⟩
  filter_upwards [h a₀ ha b₀ hb, hex] with t ht he
  intro p hp
  obtain ⟨ha', hb₁, hb₂, hq, hc⟩ := ht p hp
  have hex' := he _ _ p ha' hb₁ hb₂ (Or.inr hq) hc
  rw [Journal.Exclusion.discardedOnMass_eq_actual _ _ _ _ _ hF.measurableSet, ← discardedProbability_eq,
    show 1 / 4 * observationScale t = observationScale t / 4 by ring] at hex'
  exact hex'

private def smallVariancePairs (d : ℕ) (L : ℝ) : Set (SenderMark d) :=
  {m | 1 / 32 ≤ ‖m.1‖ ∧ ‖m.1‖ ≤ L ∧ 1 / 8 ≤ ‖m.2‖ ∧ ‖m.2‖ ≤ 2 * ‖m.1‖ + 1 / 32}

private theorem smallVariancePairs_compact (d : ℕ) (L : ℝ) : IsCompact (smallVariancePairs d L) := by
  have hc := (isCompact_closedBall (0 : Signal d) L).prod
    (isCompact_closedBall (0 : Signal d) (2 * L + 1 / 32))
  apply hc.of_isClosed_subset
  · unfold smallVariancePairs
    simp only [Set.ofPred_and]
    repeat' first | apply IsClosed.inter | apply isClosed_le <;> fun_prop
  · rintro ⟨x, u⟩ ⟨_, hx, _, hu⟩
    simp only [prodMk_mem_set_prod_eq, mem_closedBall, dist_zero_right]
    exact ⟨hx, hu.trans (by linarith)⟩

private theorem smallVariancePairs_strict {σ L : ℝ} (hσ : 0 < σ) (hσ₁ : σ ≤ 1 / 2)
    {m : SenderMark d} (hm : m ∈ smallVariancePairs d L) :
    0 < ‖m.1‖ ∧ 0 < ‖m.2‖ ∧ ‖m.2‖ < criticalHeight σ ‖m.1‖ := by
  obtain ⟨hx, _, hu, hu'⟩ := hm
  have hroot : ‖m.1‖ / σ ≤ Real.sqrt (1 + ‖m.1‖ ^ 2 / σ ^ 2) := by
    apply Real.le_sqrt_of_sq_le
    rw [div_pow]
    linarith
  have hxσ : 2 * ‖m.1‖ ≤ ‖m.1‖ / σ := by
    apply (le_div_iff₀ hσ).mpr
    nlinarith only [mul_nonneg (norm_nonneg m.1) (show 0 ≤ 1 - 2 * σ by linarith)]
  refine ⟨(by norm_num : (0 : ℝ) < 1 / 32).trans_le hx,
    (by norm_num : (0 : ℝ) < 1 / 8).trans_le hu, ?_⟩
  unfold criticalHeight
  linarith only [hu', hroot, hxσ]

private theorem small_variance_pointwise {σ t R L : ℝ} (ht : 0 < t) (hR : 0 < R)
    (haL : |affineSlope σ t| * L ≤ 1 / 8) {s : Transcript d}
    (hD : s ∈ Coarse.discarded d (affineSlope σ t) (R / 4)) (hx : ‖s.1.1‖ ≤ L * R)
    (hgood : Journal.Exclusion.scaledPair R (senderMark s) ∉ smallVariancePairs d L) :
    (1 / 256) * t * R ^ 2 ≤ tailEffort t (affineSlope σ t) s := by
  have hu := scaled_signal_lower hR haL hD hx
  have hgap : R / 32 ≤ ‖s.2.1‖ - 2 * ‖s.1.1‖ := by
    by_cases hx₀ : R / 32 ≤ ‖s.1.1‖
    · by_contra! hlt
      apply hgood
      simp only [smallVariancePairs, Set.mem_ofPred_eq, Journal.Exclusion.scaledPair,
        senderMark, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR), ← div_eq_inv_mul]
      refine ⟨(le_div_iff₀ hR).mpr (by linarith), (div_le_iff₀ hR).mpr hx,
        (le_div_iff₀ hR).mpr (by linarith), ?_⟩
      apply (div_le_iff₀ hR).mpr
      rw [add_mul, mul_assoc, div_mul_cancel₀ _ hR.ne']
      linarith
    · linarith
  have hrad := (affineSlope_spec σ ht.le).1
  apply le_trans _ (tailEffort_radial ht.le hrad.1 hrad.2 s)
  have hmul := mul_le_mul hu hgap (by positivity : 0 ≤ R / 32) (norm_nonneg s.2.1)
  nlinarith only [mul_le_mul_of_nonneg_left hmul ht.le]

private theorem small_variance_integrated_loss {σ t L : ℝ} (ht : 0 < t)
    (hR : 0 < observationScale t) (hL : 1 ≤ L) (haL : |affineSlope σ t| * L ≤ 1 / 8)
    (p : NonSignalingPolicy d) (hm : FiniteActionMoments σ p) :
    let R := observationScale t
    let D := Coarse.discarded d (affineSlope σ t) (R / 4)
    let B := rarePairEvent σ t (smallVariancePairs d L)
    let T := SourceUpper.transcriptTail d L t
    discardedProbability σ t p * ((1 / 256) * t * R ^ 2) ≤
      rareEffort σ t p + (actualLaw σ p).real B * ((1 + L ^ 2) * t * R ^ 2) +
        2 * t * (∫ s in D ∩ T, ‖s.1.1‖ ^ 2 ∂actualLaw σ p) := by
  let R := observationScale t
  let a := affineSlope σ t
  let D := Coarse.discarded d a (R / 4)
  let B := rarePairEvent σ t (smallVariancePairs d L)
  let T := SourceUpper.transcriptTail d L t
  let μ := actualLaw σ p
  let b := (1 + L ^ 2) * t * R ^ 2
  have hB := measurableSet_rarePairEvent (smallVariancePairs_compact d L).measurableSet σ t
  have hT := SourceUpper.transcriptTail_measurable d L t
  have hD := measurableSet_discarded (d := d) a (R / 4)
  have hBD : D ∩ B = B := inter_eq_self_of_subset_right fun _ h => h.1
  have hX : Integrable (fun s => ‖s.1.1‖ ^ 2) μ :=
    (actual_memLp_source σ p).integrable_norm_pow (by decide)
  have he := tailEffort_integrable σ t a p hm
  have hb : Integrable (B.indicator fun _ => b) μ := (integrable_const _).indicator hB
  have hh : Integrable (T.indicator fun s => 2 * t * ‖s.1.1‖ ^ 2) μ := (hX.const_mul _).indicator hT
  have htotal : (∫ _ in D, (1 / 256) * t * R ^ 2 ∂μ) ≤
      ∫ s in D, (tailEffort t a s + B.indicator (fun _ => b) s +
        T.indicator (fun s => 2 * t * ‖s.1.1‖ ^ 2) s) ∂μ := by
    apply setIntegral_mono_on (integrable_const _) ((he.add hb).add hh).restrict hD
    intro s hs
    simp only [Pi.add_apply]
    have ha := (affineSlope_spec σ ht.le).1
    have hf := tailEffort_loss ht.le ha.1 ha.2 s
    by_cases htail : s ∈ T
    · rw [indicator_of_mem htail]
      have hbn : 0 ≤ B.indicator (fun _ => b) s :=
        indicator_nonneg (fun _ _ => by unfold b; positivity) _
      have hx : R ≤ ‖s.1.1‖ := (le_mul_of_one_le_left hR.le hL).trans htail
      have hx' := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR.le hx 2) ht.le
      linarith only [hf, hbn, hx', mul_nonneg ht.le (sq_nonneg R)]
    rw [indicator_of_notMem htail, add_zero]
    have hx : ‖s.1.1‖ ≤ L * R := le_of_not_ge htail
    by_cases hsb : s ∈ B
    · rw [indicator_of_mem hsb]
      have hx' := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hx 2) ht.le
      unfold b
      nlinarith only [hf, hx', mul_nonneg ht.le (sq_nonneg R)]
    rw [indicator_of_notMem hsb, add_zero]
    exact small_variance_pointwise ht hR haL hs hx (fun hu => hsb ⟨hs, hu⟩)
  have hs₁ := integral_add (μ := μ.restrict D) (he.add hb).restrict hh.restrict
  have hs₂ := integral_add (μ := μ.restrict D) he.restrict hb.restrict
  simp only [Pi.add_apply] at hs₁ hs₂
  rw [hs₁, hs₂, setIntegral_const, smul_eq_mul, setIntegral_indicator hB, hBD,
    setIntegral_const, smul_eq_mul, setIntegral_indicator hT, integral_const_mul] at htotal
  exact htotal

/-- At positive source scales at or below one half, a positive gain on the
chosen rare-mass scale is eventually impossible under the bounded
near-gain hypotheses. -/
theorem eventually_not_nearGain_small_variance (d : ℕ) {σ γ : ℝ}
    (hσ : 0 < σ) (hσ₁ : σ ≤ 1 / 2) (hγ : 0 < γ) :
    ∀ᶠ t in cheapLimit, ∀ p : NonSignalingPolicy d, ¬ NearGain σ γ t p := by
  let α := rareSlope σ ^ 2
  let ξ := α + 2
  have hξ : 0 < ξ := by dsimp [ξ, α]; positivity
  let L := 1 + σ * (ξ + 1)
  have hL : 1 ≤ L := by dsimp [L]; linarith [mul_pos hσ (show 0 < ξ + 1 by linarith)]
  have hξL : ξ < L ^ 2 / σ ^ 2 := by
    apply (lt_div_iff₀ (sq_pos_of_pos hσ)).mpr
    have hsq := (sq_lt_sq₀ (show 0 ≤ σ * (ξ + 1) by positivity) (by linarith : 0 ≤ L)).mpr
      (show σ * (ξ + 1) < L by dsimp [L]; linarith)
    calc
      ξ * σ ^ 2 ≤ (ξ + 1) ^ 2 * σ ^ 2 :=
        mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg ξ]) (sq_nonneg _)
      _ = (σ * (ξ + 1)) ^ 2 := by ring
      _ < L ^ 2 := hsq
  obtain ⟨v, hv, hbad⟩ := compact_exclusion_of_pos hσ hγ (smallVariancePairs_compact d L)
    (fun _ hm => smallVariancePairs_strict hσ hσ₁ hm)
  have hzero : Tendsto (fun t : ℝ => t) cheapLimit (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hsmall := (hzero.rpow_const (p := v) (Or.inr hv.le)).const_mul (1 + L ^ 2)
  rw [Real.zero_rpow hv.ne', mul_zero] at hsmall
  have ha := (affineSlope_zero_limit σ).abs.mul_const L
  rw [abs_zero, zero_mul] at ha
  have htpos : ∀ᶠ t in cheapLimit, 0 < t ∧ t < (1 / 2048 : ℝ) :=
    eventually_cheapLimit_iff.mpr ⟨_, by norm_num, fun _ ht ht₁ => ⟨ht, ht₁⟩⟩
  have hc := correction_small_of_pos d hσ hγ (1 / 1024) (by norm_num)
  filter_upwards [htpos, observationScale_tendsto.eventually (eventually_ge_atTop (1 : ℝ)),
    (tendsto_order.mp ha).2 (1 / 8) (by norm_num), hbad,
    (tendsto_order.mp hsmall).2 (1 / 1024) (by norm_num),
    SourceUpper.eventually_actual_tail_subset_le d hσ (show 0 < L by linarith) hξ hξL,
    near_effort_correction d σ γ hγ, hc, near_power_lower d σ γ hγ zero_lt_one]
    with t ht hR ha hB hsmall htail he hc hq
  intro p hp
  let D := Coarse.discarded d (affineSlope σ t) (observationScale t / 4)
  let q := discardedProbability σ t p
  let R := observationScale t
  have hq₀ : t ^ (α + 1) ≤ q := hq p hp
  have hqp : 0 < q := (Real.rpow_pos_of_pos ht.1 _).trans_le hq₀
  have hR₀ : 0 < R := by dsimp [R]; linarith
  have hr₂ : 1 ≤ R ^ 2 := by change 1 ≤ R at hR; nlinarith [sq_nonneg (R - 1)]
  have hqr : q ≤ q * R ^ 2 := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hr₂ hqp.le
  have hX := (htail p (D ∩ SourceUpper.transcriptTail d L t) inter_subset_right).2
  have hξt : t ^ ξ = t ^ (α + 1) * t := by
    rw [show ξ = (α + 1) + (1 : ℝ) by dsimp [ξ]; ring, Real.rpow_add ht.1, Real.rpow_one]
  have ht2 : 0 ≤ 2 * t := mul_nonneg (by norm_num) ht.1.le
  have htqR : 0 < t * q * R ^ 2 := mul_pos (mul_pos ht.1 hqp) (sq_pos_of_pos hR₀)
  have hX' : 2 * t * (∫ s in D ∩ SourceUpper.transcriptTail d L t, ‖s.1.1‖ ^ 2
      ∂actualLaw σ p) ≤ (1 / 1024) * (t * q * R ^ 2) := by
    calc
      _ ≤ 2 * t * t ^ ξ := mul_le_mul_of_nonneg_left hX ht2
      _ ≤ 2 * t * ((q * R ^ 2) * t) := by
        rw [hξt]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hq₀.trans hqr) ht.1.le) ht2
      _ = (2 * t) * (t * q * R ^ 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [ht.2]) htqR.le
  have hB₀ := mul_le_mul_of_nonneg_right (hB p hp)
    (mul_nonneg (mul_nonneg (add_nonneg zero_le_one (sq_nonneg L)) ht.1.le) (sq_nonneg R))
  have hB₁ := mul_le_mul_of_nonneg_right hsmall.le htqR.le
  have htotal := small_variance_integrated_loss ht.1 hR₀ hL ha.le p hp.moments
  dsimp only at htotal
  linarith only [htotal, hB₀, hB₁, hX', he p hp, hc p hp, htqR]

end

end Journal.QuantumTest
