import Gaussian.PhysicalMass

namespace Journal.Gaussian
open Filter MeasureTheory Set Comparison ComparisonBound Coarse Posterior Threshold
open scoped Topology ENNReal
variable {d : ℕ}
set_option maxHeartbeats 800000

theorem tiny_source_tail (d : ℕ) {σ γ : ℝ} (hs : 1/2 < σ) (hγ : 0 < γ) :
    ∀ᶠ t in cheapLimit, ∀ p : NonSignalingPolicy d, NearGain σ γ t p →
      (Localization.sourceTail d σ (affineSlope σ t) ((observationScale t ^ 2)⁻¹)).toReal ≤
        discardedProbability σ t p := by
  let B := rareSlope σ ^ 2 + 1
  let M := σ*(B+1)
  let C := 2*(1+4*σ^2)
  have hσ : 0 < σ := by linarith
  have hb : 0 < B := by unfold B; positivity
  have hm : 0 < M := by unfold M; positivity
  have hξ : B < M^2/σ^2 := by
    rw [show M^2 / σ^2 = (B+1)^2 by unfold M; field_simp]
    nlinarith [sq_nonneg B]
  have ht : ∀ᶠ t in cheapLimit, 0 < t :=
    eventually_cheapLimit_iff.mpr ⟨1,zero_lt_one,fun _ hp _ => hp⟩
  have h := (RateBridge.rpow_mul_observationScale_pow_tendsto zero_lt_one 3).const_mul (C*M)
  simp only [Real.rpow_one,mul_zero] at h
  filter_upwards [ht,near_power_lower d σ γ hγ zero_lt_one,
    SourceUpper.eventually_sourceTail_le d hσ hm hb hξ,(tendsto_order.mp h).2 1 zero_lt_one,
    observationScale_tendsto.eventually (eventually_gt_atTop (0:ℝ))] with t ht hq he h hR
  intro p hp
  have ha := affineSlope_linear_bound σ ht
  have hs' : {x : Signal d | (observationScale t ^ 2)⁻¹ < ‖affineSlope σ t • x‖} ⊆
      SourceUpper.sourceTail d M t := by
    intro x hx
    change (observationScale t ^ 2)⁻¹ < ‖affineSlope σ t • x‖ at hx
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ha.1] at hx
    change M * observationScale t ≤ ‖x‖
    by_contra! hu
    have hx' := mul_le_mul ha.2 hu.le (norm_nonneg x) (show 0 ≤ C*t by unfold C; positivity)
    have hlt := mul_lt_mul_of_pos_right (hx.trans_le hx') (sq_pos_of_pos hR)
    rw [inv_mul_cancel₀ (sq_pos_of_pos hR).ne'] at hlt
    unfold C at h
    linarith only [hlt,h]
  have h' := ENNReal.toReal_mono ENNReal.ofReal_ne_top ((measure_mono hs').trans he.1)
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg ht.le _)] at h'
  exact h'.trans (hq p hp)

theorem near_bad_sender_mass (d : ℕ) {σ γ : ℝ} (hs : 1/2 < σ) (hγ : 0 < γ) :
    ∃ K > (0 : ℝ), ∀ᶠ t in cheapLimit, ∀ p : NonSignalingPolicy d, NearGain σ γ t p →
      let a := affineSlope σ t
      let R := observationScale t
      let q := discardedProbability σ t p
      (senderLaw σ p).real (Localization.smallSender a (R/4) ((R^2)⁻¹))ᶜ ≤
        K*q*R^6 ∧ keptSenderSquare σ a (R/4) p ≤ K*q*R^2 := by
  obtain ⟨K,hK,h⟩ := near_bounds d σ γ hγ
  refine ⟨K+2,by positivity,?_⟩
  filter_upwards [h,tiny_source_tail d hs hγ,observationScale_tendsto.eventually
    (eventually_ge_atTop (1:ℝ))] with t h ht hR
  intro p hp a R q
  have hr : 0 < R := zero_lt_one.trans_le hR
  have hn : 0 ≤ q := measureReal_nonneg
  have hD : 0 ≤ discardedSenderSquare σ a (R/4) p := integral_nonneg (fun _ => sq_nonneg _)
  have hB : 0 ≤ keptSenderSquare σ a (R/4) p := integral_nonneg (fun _ => sq_nonneg _)
  have hC : keptSenderSquare σ a (R/4) p ≤ K*q*R^2 :=
    (le_add_of_nonneg_right hD).trans (h p hp).sender
  refine ⟨?_,hC.trans (by linarith only [mul_nonneg hn (sq_nonneg R)])⟩
  have hd : (senderLaw σ p).real (Localization.discarded a (R/4)) = q := by
    unfold q a R
    rw [discardedProbability_sender,show (1:ℝ)/4 * observationScale t = observationScale t / 4 by ring]
  let E := keptSenderSquare σ a (R/4) p
  let z := (R^2)⁻¹
  have hz : 0 < z := by unfold z; positivity
  have he := Localization.smallSender_compl_le σ a (R/4) z p hz
  rw [Localization.senderEnergy_eq_integral _ _ _ _ (by positivity)] at he
  have hs₁ : senderLaw σ p (Localization.discarded a (R/4)) ≠ ⊤ := measure_ne_top _ _
  have hs₂ : ENNReal.ofReal E / ENNReal.ofReal (z^2) ≠ ⊤ :=
    ENNReal.div_ne_top ENNReal.ofReal_ne_top (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hz)).ne'
  have hs₃ : Localization.sourceTail d σ a z ≠ ⊤ := measure_ne_top _ _
  have hh := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
    ⟨ENNReal.add_ne_top.mpr ⟨hs₁,hs₂⟩,hs₃⟩) he
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hs₁,hs₂⟩) hs₃,ENNReal.toReal_add hs₁ hs₂,
    ENNReal.toReal_div,ENNReal.toReal_ofReal hB, ENNReal.toReal_ofReal (sq_nonneg _)] at hh
  have ht' : (Localization.sourceTail d σ a z).toReal ≤ q := ht p hp
  refine hh.trans ?_
  change (senderLaw σ p).real _ + E / z^2 + _ ≤ _
  rw [hd,show E / z^2 = E * R^4 by unfold z; field_simp]
  have he' : E * R^4 ≤ K*q*R^2*R^4 := mul_le_mul_of_nonneg_right hC (by positivity)
  linarith only [ht',he',mul_le_mul_of_nonneg_left (one_le_pow₀ hR (n := 6)) hn]

#print axioms near_bad_sender_mass
end Journal.Gaussian
