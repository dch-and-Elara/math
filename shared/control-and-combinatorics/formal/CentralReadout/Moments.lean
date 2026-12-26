import Testing.ActualMoments
import Testing.MatrixTrace
import Clipping.Projection
import Comparison.Law
import Mathlib.Probability.Kernel.MeasurableIntegral

namespace Journal.CentralReadout

open Journal.Gaussian Journal.Comparison Journal.Testing Journal.KernelBound
open MeasureTheory
open scoped BigOperators ENNReal Matrix.Norms.Elementwise ComplexOrder

noncomputable section

variable {d n : ℕ}

/-- The j-th real coordinate of the receiver outcome clipped about zero. -/
def clippedComponent (B : ℝ) (j : Fin d) (v : Signal d) : ℝ :=
  (receiverClip B 0 v) j

/-- The first moment of a clipped coordinate in the original receiver POVM. -/
def clippedMoment (B : ℝ) (p : FiniteQuantumPolicy d n) (y : Signal d) (j : Fin d) :
    QuantumMatrix n :=
  operatorMoment (p.bob.outcome y) (clippedComponent B j)

/-- Real second moment of the clipped receiver under the original marginal. -/
def clippedSecondMoment (B : ℝ) (p : NonSignalingPolicy d) (y : Signal d) : ℝ :=
  ∫ v, ‖receiverClip B 0 v‖ ^ 2 ∂receiverKernel p y

set_option maxHeartbeats 650000 in
theorem clip_zero_measurable (B : ℝ) : Measurable (fun v : Signal d => receiverClip B 0 v) := by
  have hs : MeasurableSet {v : Signal d | ‖v‖ ≤ B} :=
    measurableSet_le measurable_norm measurable_const
  have hr : Measurable (fun v : Signal d => (B / ‖v‖) • v) := by fun_prop
  have he : (fun v : Signal d => receiverClip B 0 v) =
      {v : Signal d | ‖v‖ ≤ B}.piecewise id (fun v => (B / ‖v‖) • v) := by
    funext v
    by_cases hv : ‖v‖ ≤ B
    · rw [Set.piecewise_eq_of_mem _ _ _ (show v ∈ {v : Signal d | ‖v‖ ≤ B} from hv)]
      exact receiverClip_eq_of_le (by simpa only [sub_zero] using hv)
    · rw [Set.piecewise_eq_of_notMem _ _ _ (show v ∉ {v : Signal d | ‖v‖ ≤ B} from hv)]
      simp only [receiverClip, sub_zero, hv, ite_false, zero_add]
  rw [he]
  exact measurable_id.piecewise hs hr

theorem clip_zero_norm_le {B : ℝ} (hB : 0 ≤ B) (v : Signal d) :
    ‖receiverClip B 0 v‖ ≤ B := by
  simpa only [sub_zero] using receiverClip_norm_offset_le hB 0 v

theorem clip_zero_norm_le_input {B : ℝ} (hB : 0 ≤ B) (v : Signal d) :
    ‖receiverClip B 0 v‖ ≤ ‖v‖ := by
  by_cases h : ‖v‖ ≤ B
  · rw [receiverClip_eq_of_le (by simpa only [sub_zero] using h)]
  · exact (clip_zero_norm_le hB v).trans (lt_of_not_ge h).le

theorem clippedComponent_measurable (B : ℝ) (j : Fin d) :
    Measurable (clippedComponent B j) :=
  (PiLp.continuous_apply 2 _ j).measurable.comp (clip_zero_measurable B)

theorem clippedComponent_abs_le {B : ℝ} (hB : 0 ≤ B) (j : Fin d) (v : Signal d) :
    |clippedComponent B j v| ≤ B := by
  change |(receiverClip B 0 v) j| ≤ B
  rw [← Real.norm_eq_abs]
  exact (PiLp.norm_apply_le (receiverClip B 0 v) j).trans (clip_zero_norm_le hB v)

theorem clippedSecondMoment_integrable {B : ℝ} (hB : 0 ≤ B) (p : NonSignalingPolicy d)
    (y : Signal d) : Integrable (fun v => ‖receiverClip B 0 v‖ ^ 2) (receiverKernel p y) := by
  refine (integrable_const (B ^ 2)).mono' ((clip_zero_measurable B).norm.pow_const 2).aestronglyMeasurable ?_
  refine ae_of_all _ fun v => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (clip_zero_norm_le hB v) 2

theorem clippedSecondMoment_measurable (B : ℝ) (p : NonSignalingPolicy d) :
    Measurable (clippedSecondMoment B p) :=
  (((clip_zero_measurable B).norm.pow_const 2).stronglyMeasurable.integral_kernel
    (κ := receiverKernel p)).measurable

theorem clippedSecondMoment_nonneg (B : ℝ) (p : NonSignalingPolicy d) (y : Signal d) :
    0 ≤ clippedSecondMoment B p y :=
  integral_nonneg fun _ => sq_nonneg _

theorem clippedSecondMoment_le_sq {B : ℝ} (hB : 0 ≤ B) (p : NonSignalingPolicy d) (y : Signal d) :
    clippedSecondMoment B p y ≤ B ^ 2 := by
  calc
    _ ≤ ∫ _v, B ^ 2 ∂receiverKernel p y :=
      integral_mono (clippedSecondMoment_integrable hB p y) (integrable_const _) fun v =>
        pow_le_pow_left₀ (norm_nonneg _) (clip_zero_norm_le hB v) 2
    _ = _ := by simp

/-- The scalar receiver marginal of the original quantum strategy pays
exactly the bounded readout integral for the original state. -/
theorem operatorMoment_tracePair_receiverKernel (p : FiniteQuantumPolicy d n)
    (y : Signal d) (f : Signal d → ℝ) (hf : Measurable f)
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ v, |f v| ≤ C) :
    tracePair p.rho (operatorMoment (p.bob.outcome y) f) =
      ∫ v, f v ∂receiverKernel p.toNonSignaling y := by
  apply operatorMoment_tracePair_of_measure _ _ _ _ _ hf hC hbound
  intro S hS
  rw [Measure.real, receiverKernel_apply p.toNonSignaling 0 y]
  change (((p.joint (0, y)).map Prod.snd) S).toReal = _
  rw [p.receiver_marginal_apply 0 y hS]
  exact ENNReal.toReal_ofReal (tracePair_nonneg p.rho_positive (p.bob.positive y S hS))

theorem clippedMoment_hermitian {B : ℝ} (hB : 0 ≤ B) (p : FiniteQuantumPolicy d n)
    (y : Signal d) (j : Fin d) : (clippedMoment B p y j).IsHermitian :=
  receiver_moment_hermitian p.toFiniteQuantumMeasurements y _ (clippedComponent_measurable B j)
    hB (clippedComponent_abs_le hB j)

/-- The summed squared operator moments are paid by the real clipped
second moment at each observation, even if the untruncated moment diverges. -/
theorem moment_square_sum_le_clipped_integral {B : ℝ} (hB : 0 ≤ B)
    (p : FiniteQuantumPolicy d n) (y : Signal d) :
    (∑ j : Fin d, tracePair p.rho (clippedMoment B p y j * clippedMoment B p y j)) ≤
      ∫ v, ‖receiverClip B 0 v‖ ^ 2 ∂receiverKernel p.toNonSignaling y := by
  let ν := receiverKernel p.toNonSignaling y
  have hsq (j : Fin d) (v : Signal d) : clippedComponent B j v ^ 2 ≤ B ^ 2 := by
    rw [← sq_abs (clippedComponent B j v)]
    exact pow_le_pow_left₀ (abs_nonneg _) (clippedComponent_abs_le hB j v) 2
  have hmeas (j : Fin d) : Measurable (fun v => clippedComponent B j v ^ 2) :=
    (clippedComponent_measurable B j).pow_const 2
  have hi (j : Fin d) : Integrable (fun v => clippedComponent B j v ^ 2) ν := by
    refine (integrable_const (B ^ 2)).mono' (hmeas j).aestronglyMeasurable (ae_of_all _ fun v => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hsq j v
  calc
    _ ≤ ∑ j : Fin d, tracePair p.rho (operatorMoment (p.bob.outcome y) (fun v => clippedComponent B j v ^ 2)) := by
      refine Finset.sum_le_sum fun j _ => tracePair_mono_right p.rho_positive ?_
      exact receiver_moment_square_le p.toFiniteQuantumMeasurements y _ (clippedComponent_measurable B j)
        hB (clippedComponent_abs_le hB j)
    _ = ∑ j : Fin d, ∫ v, clippedComponent B j v ^ 2 ∂ν := by
      refine Finset.sum_congr rfl fun j _ => ?_
      exact operatorMoment_tracePair_receiverKernel p y _ (hmeas j) (sq_nonneg _) fun v => by
        rw [abs_of_nonneg (sq_nonneg _)]
        exact hsq j v
    _ = _ := by
      simp_rw [EuclideanSpace.real_norm_sq_eq]
      exact (integral_finsetSum _ (fun j _ => hi j)).symm

#print axioms moment_square_sum_le_clipped_integral

end
end Journal.CentralReadout
