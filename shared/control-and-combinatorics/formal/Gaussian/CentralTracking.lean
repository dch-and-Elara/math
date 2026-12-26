import Gaussian.CentralMass
import Gaussian.CentralArithmetic
import Gaussian.PhysicalRetention
import Annulus.Real

namespace Journal.Gaussian
open Filter MeasureTheory Set Comparison Coarse Posterior Threshold Annulus Profitable
open scoped Topology ENNReal
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

private theorem scale_tracking {f m ε c P T δ : ℝ} (he : 0 ≤ ε) (he' : ε ≤ 1)
    (hc : 0 ≤ c) (hd : 0 ≤ δ*P) (hf : 1-δ ≤ (1-ε)*f)
    (ht : f*c ≤ T+m) (hm : m ≤ δ*P) :
    (1-δ)*c ≤ (1-ε)*T + δ*P := by
  have h := mul_le_mul_of_nonneg_left (ht.trans (add_le_add le_rfl hm)) (sub_nonneg.mpr he')
  linarith only [h,mul_le_mul_of_nonneg_right hf hc,mul_nonneg he hd]

/-- Uniformly in the measurable test window, and for every finite-energy
policy with the prescribed lower gain. -/
theorem central_tracking (d : ℕ) {σ : ℝ} (hs : 1/2 < σ) :
    ∃ ρ > (0 : ℝ), 1 < crossoverSlope σ-ρ ∧ ∀ γ > (0 : ℝ), ∀ δ > (0 : ℝ),
      ∀ᶠ t in cheapLimit, ∀ p : NonSignalingPolicy d, NearGain σ γ t p →
        let a := affineSlope σ t
        let R := observationScale t
        ∀ W : Set (Signal d), MeasurableSet W →
          W ⊆ radialAnnulus d R (crossoverSlope σ-ρ) (crossoverSlope σ+ρ) →
          (1-δ)*(centralReceiverSquare p W).toReal ≤
            (1-t^(1/4:ℝ))*keptTrackingSquare σ a (gain (a*σ)) (R/4) p +
              δ*(t*rareMassScale σ t) := by
  obtain ⟨ρ,hρ,hρ',ξ,hξ,hgap,hξ'⟩ := central_radii hs
  refine ⟨ρ,hρ,hρ',fun γ hγ δ hδ => ?_⟩
  obtain ⟨K,hK,hk⟩ := near_bad_sender_mass d hs hγ
  let M := crossoverSlope σ + ρ
  have hM : 0 < M := by unfold M; linarith
  let A := (2*(1+4*σ^2))^4 * σ^4
  let L := 2*(1+δ⁻¹)
  let C := centralErrorFactor K (clipMultiple σ) M A L
  have hA : 0 ≤ A := by unfold A; positivity
  have hL : 0 < L := by unfold L; positivity
  have hC : 0 < C := by unfold C centralErrorFactor; positivity
  have ht' : ∀ᶠ t in cheapLimit, 0 < t ∧ t < 1 :=
    eventually_cheapLimit_iff.mpr ⟨1,zero_lt_one,fun _ h h' => ⟨h,h'⟩⟩
  have hw := SourceUpper.eventually_sourceTail_le d (σ := 1) zero_lt_one
    (zero_lt_one.trans hρ') (zero_lt_one.trans hξ) (by simpa using hξ')
  filter_upwards [ht',hk,hw,central_power_error d hs hγ hξ hgap (div_pos hδ hC),
    central_factor_eventually M hδ,observationScale_tendsto.eventually (eventually_gt_atTop (0:ℝ))]
    with t ht hk hw herr hf hr
  intro p hp a R W hW hS
  let β := gain (a*σ)
  have hb : 0 ≤ β := div_nonneg (sq_nonneg _) (variance_pos _).le
  have hb' : β ≤ 1 := (div_le_iff₀ (variance_pos _)).mpr (by unfold variance; linarith)
  have hl := centralReceiverSquare_toReal_le_keptTracking σ a β (R/4) ((R^2)⁻¹)
    (clipRadius σ t) (M*R) δ p (div_nonneg hr.le (by norm_num))
    (inv_nonneg.mpr (sq_nonneg _)) hδ hb hb' hp.bounded hW (mul_nonneg hM.le hr.le)
    (fun y hy => (hS hy).2)
  have hwt : (sourceLaw d 1).real W ≤ t^ξ := by
    have hsub : W ⊆ SourceUpper.sourceTail d (crossoverSlope σ-ρ) t := fun _ hy => (hS hy).1
    have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top ((measure_mono hsub).trans hw.1)
    rwa [ENNReal.toReal_ofReal (Real.rpow_nonneg ht.1.le _)] at hh
  obtain ⟨hm,he⟩ := hk p hp
  obtain ⟨h₁,h₂,h₃⟩ := herr p hp
  have hβ : β^2 ≤ A*t^4 := gain_fourth_bound σ ht.1
  have hi := central_arithmetic (B := clipMultiple σ) (M := M) ht.1 hK hL.le hA
    measureReal_nonneg hwt hm he hβ measureReal_nonneg h₁ h₂ h₃
  change _ ≤ C * (δ/C*(t*rareMassScale σ t)) at hi
  rw [← mul_assoc,mul_div_cancel₀ _ hC.ne'] at hi
  have htP : 0 < t*rareMassScale σ t := by
    simpa only [firstGainScale,one_mul] using firstGainScale_pos (σ := σ) zero_lt_one ht.1 ht.2
  exact scale_tracking (Real.rpow_nonneg ht.1.le _) (Real.rpow_le_one ht.1.le ht.2.le (by norm_num))
    ENNReal.toReal_nonneg (mul_pos hδ htP).le hf hl hi

#print axioms central_tracking
end Journal.Gaussian
