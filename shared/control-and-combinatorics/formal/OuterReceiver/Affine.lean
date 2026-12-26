import OuterReceiver.Marginal
import Correction.Uniform
import RateBridge.Asymptotics

namespace Journal.OuterReceiver

open Gaussian Gaussian.Threshold Comparison ComparisonBound Posterior SourceUpper
  Coarse Filter MeasureTheory Set
open scoped Topology

set_option maxRecDepth 4096
set_option maxHeartbeats 1300000

noncomputable section

variable {d : ℕ}

private theorem offset_gain_bound (b : ℝ) : |1 - gain b| ≤ 1 := by
  have hb : gain b ≤ 1 := (div_le_iff₀ (variance_pos b)).mpr (by unfold variance; linarith)
  have hb₀ : 0 ≤ gain b := div_nonneg (sq_nonneg _) (variance_pos b).le
  rw [abs_of_nonneg (sub_nonneg.mpr hb)]
  linarith

private theorem receiverOffset_sq_pointwise (β B : ℝ) (hβ : |1-β| ≤ 1) (s : Transcript d)
    (hB : ‖s.2.2 - s.1.2‖ ≤ B) :
    ‖receiverOffset β s‖^2 ≤ 2 * B^2 + 2 * ‖s.1.2‖^2 := by
  have hsplit : receiverOffset β s = (s.2.2 - s.1.2) + (1-β) • s.1.2 := by
    unfold receiverOffset
    rw [sub_smul, one_smul]
    abel
  have hn : ‖receiverOffset β s‖ ≤ B + ‖s.1.2‖ := by
    rw [hsplit]
    refine (norm_add_le _ _).trans (add_le_add hB ?_)
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) hβ
  exact (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans
    (by nlinarith only [sq_nonneg (B - ‖s.1.2‖)])

/-- The clipped receiver offset on the far-observation tail has the same
arbitrarily large power decay available for that Gaussian tail. -/
theorem affine_receiverOffset_observationTail_eventually_le (d : ℕ) (σ : ℝ)
    {M ξ : ℝ} (hM : 0 < M) (hξ : 0 < ξ) (hξM : ξ < M^2/4) :
    ∀ᶠ t in cheapLimit, ∀ p : NonSignalingPolicy d, ReceiverBound p (clipRadius σ t) →
      let a := affineSlope σ t
      let β := gain (a * σ)
      (∫ s in observationTail d M t, ‖receiverOffset β s‖^2 ∂law σ p (affineAction a)) ≤
        (2 * clipMultiple σ ^ 2 + 2) * t^ξ * observationScale t^2 := by
  have ht : ∀ᶠ t in cheapLimit, 0 < t :=
    eventually_cheapLimit_iff.mpr ⟨1,zero_lt_one,fun _ ht _ => ht⟩
  filter_upwards [affine_observationTail_eventually_le d σ hM hξ hξM, ht,
    observationScale_tendsto.eventually (eventually_ge_atTop (1 : ℝ))] with t htail ht hR
  intro p hp
  let a := affineSlope σ t
  let β := gain (a * σ)
  let B := clipRadius σ t
  let μ := law σ p (affineAction a)
  let U := observationTail d M t
  let f : Transcript d → ℝ := fun s => ‖receiverOffset β s‖^2
  let g : Transcript d → ℝ := fun s => ‖s.1.2‖^2
  let := law_probability σ p (measurable_affineAction a)
  have hcap : ∀ᵐ s ∂μ, ‖s.2.2 - s.1.2‖ ≤ B :=
    (withDensity_absolutelyContinuous _ _).ae_le (hp.static σ)
  have hr := (receiverOffset_moments_of_static_bound σ a β 0 B p le_rfl (hp.static σ)).2
  have hi : Integrable f μ := hr.integrable_norm_pow (by decide)
  have hg : Integrable g μ := by
    have hi' : Integrable (fun y : Signal d => ‖y‖^2) (μ.map (fun s : Transcript d => s.1.2)) := by
      rw [show μ.map (fun s : Transcript d => s.1.2) = _ from affine_observation_map σ a p]
      exact source_square_integrable d _
    exact (integrable_map_measure (by fun_prop) measurable_observation.aemeasurable).mp hi'
  have hpt : ∀ᵐ s ∂μ, f s ≤ 2 * B^2 + 2 * g s := by
    filter_upwards [hcap] with s hs
    exact receiverOffset_sq_pointwise β B (offset_gain_bound _) s hs
  have h₁ : Integrable (fun _ : Transcript d => 2 * B^2) μ := integrable_const _
  have h₂ : Integrable (fun s => 2 * g s) μ := hg.const_mul _
  have hsum : Integrable (fun s => 2 * B^2 + 2 * g s) μ := h₁.add h₂
  have hB : B^2 = clipMultiple σ ^ 2 * observationScale t^2 := by unfold B clipRadius; rw [mul_pow]
  have hy : 0 ≤ t^ξ := Real.rpow_nonneg ht.le _
  change (∫ s in U, f s ∂μ) ≤ _
  calc
    _ ≤ ∫ s in U, 2 * B^2 + 2 * g s ∂μ :=
      setIntegral_mono_ae hi.restrict hsum.restrict hpt
    _ = 2 * B^2 * μ.real U + 2 * (∫ s in U, g s ∂μ) := by
      rw [integral_add h₁.restrict h₂.restrict, setIntegral_const, smul_eq_mul,
        integral_const_mul, mul_comm (μ.real U)]
    _ ≤ 2 * B^2 * t^ξ + 2 * t^ξ :=
      add_le_add (mul_le_mul_of_nonneg_left (htail p).1 (by positivity))
        (mul_le_mul_of_nonneg_left (htail p).2 (by norm_num))
    _ ≤ _ := by
      rw [hB]
      have hR₂ : 1 ≤ observationScale t ^ 2 := one_le_pow₀ hR
      have h := mul_le_mul_of_nonneg_left hR₂ (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hy)
      nlinarith only [h]

private theorem power_absorb_half (K : ℝ) {ξ ν : ℝ} (hν : ν < ξ) (N : ℕ) :
    ∀ᶠ t in cheapLimit, K * t^ξ * observationScale t^N ≤ t^ν / 2 := by
  have h := (RateBridge.rpow_mul_observationScale_pow_tendsto (sub_pos.mpr hν) N).mul_const (2*K)
  rw [zero_mul] at h
  have ht : ∀ᶠ t in cheapLimit, 0 < t :=
    eventually_cheapLimit_iff.mpr ⟨1,zero_lt_one,fun _ ht _ => ht⟩
  filter_upwards [ht, h.eventually (Iio_mem_nhds zero_lt_one)] with t ht hf
  have hf' : (t^(ξ-ν) * observationScale t^N) * (2*K) < 1 := hf
  have hu := mul_le_mul_of_nonneg_right hf'.le (Real.rpow_nonneg ht.le ν)
  rw [show (t^(ξ-ν) * observationScale t^N * (2*K)) * t^ν =
      2 * (K * t^ξ * observationScale t^N) by
    calc
      _ = (t^(ξ-ν) * t^ν) * (2*K*observationScale t^N) := by ring
      _ = _ := by rw [← Real.rpow_add ht, sub_add_cancel]; ring, one_mul] at hu
  linarith only [hu]

/-- The reference receiver-square loss on a fixed large-source region has a
strict positive power saving over the discarded probability times R². -/
theorem near_affine_receiverOffset_sq_outer_source (d : ℕ) {σ γ η : ℝ}
    (hσ : 0 < σ) (hγ : 0 < γ) (hη : 0 < η) :
    ∃ ν > (0 : ℝ), ∀ᶠ t in cheapLimit, ∀ p : NonSignalingPolicy d, NearGain σ γ t p →
      let a := affineSlope σ t
      let β := gain (a * σ)
      let R := observationScale t
      let q := discardedProbability σ t p
      (∫ s in {s : Transcript d | η * R ≤ ‖s.1.1‖}, ‖receiverOffset β s‖^2
          ∂law σ p (affineAction a)) ≤ t^ν * q * R^2 := by
  let θ := rareSlope σ^2 + 1
  let ξ := θ + 2
  let M := 2 * (ξ + 1)
  have hξ : 0 < ξ := by unfold ξ θ; positivity
  have hM : 0 < M := by unfold M; positivity
  have hξM : ξ < M^2/4 := by unfold M; nlinarith only [sq_nonneg ξ, hξ]
  obtain ⟨Cs, hCs, νs, hνs, hinside⟩ :=
    OuterSource.affine_receiverOffset_sq_eventually_le_of_receiverBound d hσ hη hM
  obtain ⟨Cr, hCr, href⟩ := Correction.near_reference_receiverOffset_sq d σ γ hγ
  let K := 2 * clipMultiple σ ^ 2 + 2
  let ν := min νs 2 / 2
  have hv : 0 < min νs (2:ℝ) := lt_min hνs (by norm_num)
  have hν : 0 < ν := half_pos hv
  have hνs' : ν < νs := (half_lt_self hv).trans_le (min_le_left _ _)
  have hν2' : ν < 2 := (half_lt_self hv).trans_le (min_le_right _ _)
  refine ⟨ν, hν, ?_⟩
  have ht0 : ∀ᶠ t in cheapLimit, 0 < t :=
    eventually_cheapLimit_iff.mpr ⟨1,zero_lt_one,fun _ ht _ => ht⟩
  filter_upwards [ht0, hinside, href, affine_receiverOffset_observationTail_eventually_le d σ hM hξ hξM,
    near_power_lower d σ γ hγ (η := 1) zero_lt_one,
    power_absorb_half (Cs * Cr) hνs' 2, power_absorb_half K hν2' 0] with
    t ht hinside href htail hq hsmall₁ hsmall₂
  intro p hp
  let a := affineSlope σ t
  let β := gain (a * σ)
  let R := observationScale t
  let q := discardedProbability σ t p
  let μ := law σ p (affineAction a)
  let J := {s : Transcript d | η * R ≤ ‖s.1.1‖}
  let I := OuterSource.outerEvent d η M R
  let U := observationTail d M t
  let f : Transcript d → ℝ := fun s => ‖receiverOffset β s‖^2
  have hq₀ : 0 ≤ q := measureReal_nonneg
  have hq' : t^θ ≤ q := hq p hp
  have hi : Integrable f μ :=
    ((receiverOffset_moments_of_static_bound σ a β 0 (clipRadius σ t) p le_rfl
      (hp.bounded.static σ)).2.integrable_norm_pow (by decide))
  have hI : I ⊆ J := fun _ hs => hs.1
  have hU : J \ I ⊆ U := by
    intro s hs
    change M * R ≤ ‖s.1.2‖
    have h : ¬ ‖s.1.2‖ ≤ M * R := fun h => hs.2 ⟨hs.1, h⟩
    exact (lt_of_not_ge h).le
  have hIn : (∫ s in I, f s ∂μ) ≤ (t^ν / 2) * (q * R^2) := by
    have h₁ : (∫ s in I, f s ∂μ) ≤ Cs * t^νs * ∫ s, f s ∂μ :=
      hinside p β (clipRadius σ t) hp.bounded
    have h₂ : (∫ s, f s ∂μ) ≤ Cr * q * R^4 := href p hp
    have h₃ : (Cs * Cr) * t^νs * R^2 ≤ t^ν / 2 := hsmall₁
    calc
      _ ≤ (Cs * t^νs) * (Cr * q * R^4) := h₁.trans
        (mul_le_mul_of_nonneg_left h₂ (mul_nonneg hCs.le (Real.rpow_nonneg ht.le νs)))
      _ = ((Cs * Cr) * t^νs * R^2) * (q * R^2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h₃ (mul_nonneg hq₀ (sq_nonneg _))
  have hOut : (∫ s in U, f s ∂μ) ≤ (t^ν / 2) * (q * R^2) := by
    have h₁ : (∫ s in U, f s ∂μ) ≤ K * t^ξ * R^2 := htail p hp.bounded
    have h₂ : K * t^(2:ℝ) ≤ t^ν / 2 := by simpa only [pow_zero, mul_one] using hsmall₂
    have hK : 0 ≤ K := by unfold K; positivity
    calc
      _ ≤ K * t^ξ * R^2 := h₁
      _ = (K * t^(2:ℝ)) * (t^θ * R^2) := by
        rw [show ξ = 2 + θ by unfold ξ; ring, Real.rpow_add ht]
        ring
      _ ≤ (K * t^(2:ℝ)) * (q * R^2) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hq' (sq_nonneg _))
        (mul_nonneg hK (Real.rpow_nonneg ht.le _))
      _ ≤ _ := mul_le_mul_of_nonneg_right h₂ (mul_nonneg hq₀ (sq_nonneg _))
  have hcopy : (∫ s in J \ I, f s ∂μ) ≤ ∫ s in U, f s ∂μ :=
    setIntegral_mono_set hi.restrict (ae_of_all _ fun _ => sq_nonneg _) (Eventually.of_forall hU)
  have hsplit := setIntegral_sdiff (OuterSource.outerEvent_measurable d η M R) hi.restrict hI
  change (∫ s in J, f s ∂μ) ≤ t^ν * q * R^2
  calc
    _ = (∫ s in J \ I, f s ∂μ) + ∫ s in I, f s ∂μ := by linarith only [hsplit]
    _ ≤ (t^ν / 2) * (q * R^2) + (t^ν / 2) * (q * R^2) :=
      add_le_add (hcopy.trans hOut) hIn
    _ = _ := by ring

end

#print axioms affine_receiverOffset_observationTail_eventually_le
#print axioms near_affine_receiverOffset_sq_outer_source

end Journal.OuterReceiver
