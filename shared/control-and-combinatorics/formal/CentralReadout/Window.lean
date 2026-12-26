import CentralReadout.Moments
import Annulus.Reference
import Gaussian.NearGain
import Gaussian.SourceMoment

namespace Journal.CentralReadout

open Journal.Gaussian Journal.Annulus Journal.Comparison MeasureTheory
open scoped ENNReal

noncomputable section

variable {d n : ℕ}

private theorem clippedSecondMoment_ofReal {B : ℝ} (hB : 0 ≤ B) (p : NonSignalingPolicy d)
    (y : Signal d) :
    ENNReal.ofReal (clippedSecondMoment B p y) =
      ∫⁻ v, ENNReal.ofReal (‖receiverClip B 0 v‖ ^ 2) ∂receiverKernel p y :=
  ofReal_integral_eq_lintegral_ofReal (clippedSecondMoment_integrable hB p y)
    (ae_of_all _ fun _ => sq_nonneg _)

private theorem ofReal_noiseLikelihood (y : Signal d) :
    ENNReal.ofReal (noiseLikelihood y).toReal = noiseLikelihood y :=
  ENNReal.ofReal_toReal ENNReal.ofReal_ne_top

/-- Gaussian weighting preserves integrability of the bounded clipped moment
over observation space. -/
theorem weightedClippedSecondMoment_integrable {B : ℝ} (hB : 0 ≤ B) (p : NonSignalingPolicy d) :
    Integrable (fun y => (noiseLikelihood y).toReal * clippedSecondMoment B p y) := by
  have hm : Measurable (fun y => (noiseLikelihood y).toReal * clippedSecondMoment B p y) :=
    (noiseLikelihood_measurable d).ennreal_toReal.mul (clippedSecondMoment_measurable B p)
  have hn (y : Signal d) : 0 ≤ (noiseLikelihood y).toReal * clippedSecondMoment B p y :=
    mul_nonneg ENNReal.toReal_nonneg (clippedSecondMoment_nonneg B p y)
  refine ⟨hm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (ae_of_all _ hn)).mpr ?_⟩
  calc
    _ ≤ ∫⁻ y : Signal d, noiseLikelihood y * ENNReal.ofReal (B ^ 2) := by
      refine lintegral_mono fun y => ?_
      rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ofReal_noiseLikelihood]
      exact mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal (clippedSecondMoment_le_sq hB p y)) zero_le
    _ = ENNReal.ofReal (B ^ 2) := by
      rw [lintegral_mul_const _ (noiseLikelihood_measurable d), noiseLikelihood_integrates_to_one, one_mul]
    _ < ⊤ := ENNReal.ofReal_lt_top

/-- The clipped quadratic charge on any window is bounded by the original
Gaussian-weighted receiver charge, whenever the latter is finite. -/
theorem clipped_window_integral_le {B : ℝ} (hB : 0 ≤ B) (p : NonSignalingPolicy d)
    (W : Set (Signal d)) (hfinite : centralReceiverSquare p W ≠ ⊤) :
    (∫ y in W, (noiseLikelihood y).toReal * clippedSecondMoment B p y) ≤
      (centralReceiverSquare p W).toReal := by
  have hn (y : Signal d) : 0 ≤ (noiseLikelihood y).toReal * clippedSecondMoment B p y :=
    mul_nonneg ENNReal.toReal_nonneg (clippedSecondMoment_nonneg B p y)
  have hle : (∫⁻ y in W, ENNReal.ofReal ((noiseLikelihood y).toReal * clippedSecondMoment B p y)) ≤
      centralReceiverSquare p W := by
    refine lintegral_mono fun y => ?_
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ofReal_noiseLikelihood,
      clippedSecondMoment_ofReal hB]
    exact mul_le_mul_of_nonneg_left (lintegral_mono fun v =>
      ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (clip_zero_norm_le_input hB v) 2))
      zero_le
  rw [← ofReal_integral_eq_lintegral_ofReal (weightedClippedSecondMoment_integrable hB p).restrict
    (ae_of_all _ hn)] at hle
  have h := ENNReal.toReal_mono hfinite hle
  rwa [ENNReal.toReal_ofReal (integral_nonneg hn)] at h

/-- An offset bound on the original receiver makes every central charge
finite, including on unbounded observation windows. -/
theorem centralReceiverSquare_ne_top_of_receiverBound (p : NonSignalingPolicy d)
    {C : ℝ} (hcap : ReceiverBound p C) (W : Set (Signal d)) :
    centralReceiverSquare p W ≠ ⊤ := by
  let G : Signal d → ℝ := fun y => 2 * C ^ 2 + 2 * ‖y‖ ^ 2
  have hGmeas : Measurable G := by unfold G; fun_prop
  have hG : Integrable G (sourceLaw d 1) :=
    (integrable_const _).add ((source_square_integrable d 1).const_mul 2)
  have hG₀ (y : Signal d) : 0 ≤ G y := by unfold G; positivity
  have hpoint (y : Signal d) :
      (∫⁻ v, ENNReal.ofReal (‖v‖ ^ 2) ∂receiverKernel p y) ≤ ENNReal.ofReal (G y) := by
    have hv : ∀ᵐ v ∂receiverKernel p y, ‖v - y‖ ≤ C := by
      rw [receiverKernel_apply p 0 y,
        ae_map_iff measurable_snd.aemeasurable (measurableSet_le (by fun_prop) measurable_const)]
      exact hcap 0 y
    refine (lintegral_mono_ae (g := fun _ => ENNReal.ofReal (G y)) ?_).trans_eq ?_
    · filter_upwards [hv] with v hv
      have htri := norm_add_le (v - y) y
      rw [sub_add_cancel] at htri
      have hnorm : ‖v‖ ≤ |C| + ‖y‖ := htri.trans (add_le_add (hv.trans (le_abs_self C)) le_rfl)
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      apply ENNReal.ofReal_le_ofReal
      dsimp [G]
      nlinarith only [hsq, sq_nonneg (|C| - ‖y‖), sq_abs C]
    · simp only [lintegral_const, measure_univ, mul_one]
  have hle : centralReceiverSquare p W ≤ ∫⁻ y : Signal d, noiseLikelihood y * ENNReal.ofReal (G y) := by
    unfold centralReceiverSquare
    refine (lintegral_mono fun y => mul_le_mul_of_nonneg_left (hpoint y) zero_le).trans ?_
    exact lintegral_mono' Measure.restrict_le_self le_rfl
  rw [← physical_noise_test hGmeas.ennreal_ofReal,
    ← ofReal_integral_eq_lintegral_ofReal hG (ae_of_all _ hG₀)] at hle
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle

/-- NearGain supplies the receiver cap, so the clipped central comparison
applies to every window of the original finite-dimensional quantum policy. -/
theorem clipped_window_integral_le_nearGain {B σ γ t : ℝ} (hB : 0 ≤ B)
    (p : FiniteQuantumPolicy d n) (hp : NearGain σ γ t p.toNonSignaling)
    (W : Set (Signal d)) :
    (∫ y in W, (noiseLikelihood y).toReal * clippedSecondMoment B p.toNonSignaling y) ≤
      (centralReceiverSquare p.toNonSignaling W).toReal :=
  clipped_window_integral_le hB p.toNonSignaling W
    (centralReceiverSquare_ne_top_of_receiverBound p.toNonSignaling hp.bounded W)

#print axioms clipped_window_integral_le
#print axioms centralReceiverSquare_ne_top_of_receiverBound
#print axioms clipped_window_integral_le_nearGain

end
end Journal.CentralReadout
