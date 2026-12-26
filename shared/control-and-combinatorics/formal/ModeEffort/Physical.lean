import ModeEffort.FirstMoment
import Gaussian.TrimEffort

namespace Journal.ModeEffort

open Journal.Gaussian Journal.Gaussian.Threshold
open MeasureTheory Set
open scoped RealInnerProductSpace

noncomputable section

variable {d : ℕ}

/-- Pointwise effort gain at the fixed mode centre in the physical source model. -/
theorem zeroGain_longitudinal_eq {σ R : ℝ} (hσ : 0 < σ) (hR : 0 < R)
    {e : Signal d} (he : ‖e‖ = 1) (z : ℝ) (x : Signal d) :
    zeroGain (height σ R z • e) x =
      height σ R z / R * (2 * σ * longitudinal σ R e x - z) := by
  rw [zeroGain, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, he, mul_one, sq_abs,
    real_inner_smul_left]
  unfold height longitudinal projection
  field_simp [hσ.ne', hR.ne']
  ring

/-- Exact conversion of the source first moment to effort normalized by the
rare mass scale. -/
theorem normalized_mode_effort_eq {σ R m : ℝ} (hσ : 0 < σ) (hR : 0 < R)
    {e : Signal d} (he : ‖e‖ = 1) (z : ℝ) {S : Set (Signal d)}
    (hmass : (sourceLaw d σ).real S = m * sourceMass σ R) :
    (∫ x in S, zeroGain (height σ R z • e) x ∂sourceLaw d σ) / sourceMass σ R =
      height σ R z / R *
        (2 * σ * ((∫ x in S, longitudinal σ R e x ∂sourceLaw d σ) / sourceMass σ R) - z * m) := by
  have hP : 0 < sourceMass σ R := div_pos (phi_pos _) hR
  have hu := (longitudinal_integrable hσ R he).restrict (s := S)
  simp_rw [zeroGain_longitudinal_eq hσ hR he z]
  rw [integral_const_mul, integral_sub (hu.const_mul _) (integrable_const z), integral_const_mul,
    setIntegral_const, smul_eq_mul, hmass]
  field_simp [hP.ne']

/-- The upper bound for one fixed mode at positive scale and nonnegative height. -/
theorem normalized_mode_effort_le {σ R m z : ℝ} (hσ : 0 < σ) (hR : 0 < R)
    (hb : 0 < sourceLevel σ R / R) (hh : 0 ≤ height σ R z)
    {e : Signal d} (he : ‖e‖ = 1) {S : Set (Signal d)} (hS : MeasurableSet S)
    (hmass : (sourceLaw d σ).real S = m * sourceMass σ R) :
    (∫ x in S, zeroGain (height σ R z • e) x ∂sourceLaw d σ) / sourceMass σ R ≤
      finiteEffort σ R m z := by
  rw [normalized_mode_effort_eq hσ hR he z hmass]
  have hmoment := source_firstMoment_le hσ hR hb he hS hmass
  have h := mul_le_mul_of_nonneg_left hmoment (by positivity : 0 ≤ 2 * σ)
  refine (mul_le_mul_of_nonneg_left (sub_le_sub_right h (z * m)) (div_nonneg hh hR.le)).trans_eq ?_
  unfold finiteEffort
  ring

/-- Actual source effort of a deterministic policy on an event where its
sender has been replaced by the single mode centre. -/
theorem physical_effort_le {σ t m z : ℝ} (hσ : 0 < σ) (ht : 0 < t) (ht1 : t < 1)
    (hb : 0 < sourceLevel σ (observationScale t) / observationScale t)
    (hh : 0 ≤ height σ (observationScale t) z) {e : Signal d} (he : ‖e‖ = 1)
    (p : DeterministicPolicy d) {S : Set (Signal d)} (hS : MeasurableSet S)
    (hmass : (sourceLaw d σ).real S = m * rareMassScale σ t)
    (hmode : ∀ x ∈ S, p.sender x = height σ (observationScale t) z • e) :
    (∫ x in S, t * (‖x‖ ^ 2 - ‖p.sender x - x‖ ^ 2) ∂sourceLaw d σ) /
      (t * rareMassScale σ t) ≤ finiteEffort σ (observationScale t) m z := by
  let R := observationScale t
  have hR : 0 < R := Real.sqrt_pos.mpr (mul_pos (by norm_num)
    (Real.log_pos ((lt_div_iff₀ ht).mpr (by simpa using ht1))))
  have heq : (∫ x in S, t * (‖x‖ ^ 2 - ‖p.sender x - x‖ ^ 2) ∂sourceLaw d σ) =
      ∫ x in S, t * zeroGain (height σ R z • e) x ∂sourceLaw d σ := by
    refine setIntegral_congr_fun hS fun x hx => ?_
    rw [hmode x hx, zeroGain]
  rw [heq, integral_const_mul, mul_div_mul_left _ _ ht.ne', ← sourceMass_eq σ t]
  exact normalized_mode_effort_le hσ hR hb hh he hS hmass

/-- An explicit (mR^2) bound when the source and the fixed centre both
have norms bounded by fixed multiples of the observation scale. -/
theorem normalized_mode_effort_crude {σ R m M H : ℝ} (hR : 0 < R)
    (v : Signal d) (hv : ‖v‖ ≤ H * R) {S : Set (Signal d)} (hS : MeasurableSet S)
    (hx : ∀ x ∈ S, ‖x‖ ≤ M * R) (hmass : (sourceLaw d σ).real S = m * sourceMass σ R) :
    ‖(∫ x in S, zeroGain v x ∂sourceLaw d σ) / sourceMass σ R‖ ≤
      (2 * H ^ 2 + M ^ 2) * m * R ^ 2 := by
  have hP : 0 < sourceMass σ R := div_pos (phi_pos _) hR
  rw [norm_div, Real.norm_eq_abs (sourceMass σ R), abs_of_pos hP]
  calc
    _ ≤ (∫ x in S, ‖zeroGain v x‖ ∂sourceLaw d σ) / sourceMass σ R :=
      div_le_div_of_nonneg_right (norm_integral_le_integral_norm _) hP.le
    _ ≤ (∫ _x in S, (2 * (H * R) ^ 2 + (M * R) ^ 2) ∂sourceLaw d σ) / sourceMass σ R := by
      apply div_le_div_of_nonneg_right _ hP.le
      refine setIntegral_mono_on (zeroGain_integrable σ v).norm.restrict (integrable_const _) hS ?_
      intro x hs
      refine (zeroGain_bound v x).trans ?_
      have h1 := pow_le_pow_left₀ (norm_nonneg v) hv 2
      have h2 := pow_le_pow_left₀ (norm_nonneg x) (hx x hs) 2
      linarith only [h1, h2]
    _ = _ := by
      rw [setIntegral_const, smul_eq_mul, hmass]
      field_simp [hP.ne']

#print axioms normalized_mode_effort_le
#print axioms physical_effort_le
#print axioms normalized_mode_effort_crude

end
end Journal.ModeEffort
