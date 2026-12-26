import NSGain.Witness
import LinearControl.Moments
import ClassicalAchieve.Effort

namespace Journal.NSGain

open Gaussian Gaussian.Threshold Fractional Filter MeasureTheory Set
open ClassicalAchieve (affineEffort centres effortLimit plateaux)
open scoped ENNReal Topology

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

noncomputable section

variable {d n : ℕ}

def effortIntegral (σ : ℝ) (p : NonSignalingPolicy d) : ℝ≥0∞ :=
  ∫⁻ q, ENNReal.ofReal (‖q.2.1 - q.1.1‖^2) ∂actualLaw σ p

def channelEffort (σ : ℝ) (p : NonSignalingPolicy d) : ℝ := (effortIntegral σ p).toReal

theorem cost_components (σ t : ℝ) (p : NonSignalingPolicy d) :
    policyCost σ t p = ENNReal.ofReal t * effortIntegral σ p + tracking σ p := by
  unfold policyCost effortIntegral tracking
  rw [lintegral_add_left (by fun_prop), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

theorem real_cost_components (σ t : ℝ) (ht : 0 ≤ t) (p : NonSignalingPolicy d)
    (hp : FiniteActionMoments σ p) :
    (policyCost σ t p).toReal = t * channelEffort σ p + (tracking σ p).toReal := by
  have h := policyCost_finite_of_moments (t := 1) hp
  rw [cost_components, ENNReal.ofReal_one, one_mul, ENNReal.add_lt_top] at h
  rw [cost_components, ENNReal.toReal_add
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top h.1.ne) h.2.ne,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal ht, channelEffort]

def expectedEffort (w : Weights n) (e : Fin n → Signal d) (σ m z t : ℝ) (x : Signal d) : ℝ :=
  ∑ u : Outcome n, senderMass w (source e σ m t |>.mode x) u *
    ‖(sender e σ z t).action u x - x‖^2

theorem expectedEffort_nonneg (w : Weights n) (e : Fin n → Signal d) (σ m z t : ℝ)
    (x : Signal d) : 0 ≤ expectedEffort w e σ m z t x :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (senderMass_nonneg w _ _) (sq_nonneg _)

def effortSaving (w : Weights n) (e : Fin n → Signal d) (σ z t : ℝ) (i : Fin n)
    (x : Signal d) : ℝ :=
  w.mass i * (‖affineSlope σ t • x - x‖^2 -
    ‖centres e σ z (observationScale t) i - x‖^2)

theorem expectedEffort_eq (w : Weights n) (e : Fin n → Signal d) (σ m z t : ℝ) (x : Signal d) :
    expectedEffort w e σ m z t x = ‖affineSlope σ t • x - x‖^2 -
      ∑ i, (plateaux e σ m t i).indicator (effortSaving w e σ z t i) x := by
  classical
  unfold expectedEffort
  cases hs : (source e σ m t).mode x with
  | none =>
    have h := (source_none e σ m t x).mp hs
    rw [Fintype.sum_option]
    simp [Set.indicator_of_notMem (h _), sender, plateauActions]
  | some i =>
    have hx := (source_some e σ m t x i).mp hs
    rw [Fintype.sum_option, senderMass_default, Finset.sum_eq_single i, Finset.sum_eq_single i]
    · rw [Set.indicator_of_mem hx, senderMass_active]
      simp only [sender, plateauActions, effortSaving]
      ring
    · intro j _ hj
      exact Set.indicator_of_notMem (fun hjx =>
        Set.disjoint_left.mp (assigned_disjoint e (fun _ => m) σ (observationScale t) hj) hjx hx) _
    · simp
    · intro j _ hj
      rw [senderMass_only_trigger w hj, zero_mul]
    · simp

private theorem affine_displacement (σ α : ℝ) :
    Integrable (fun x : Signal d => ‖α • x - x‖^2) (sourceLaw d σ) := by
  have h (x : Signal d) : α • x - x = (α - 1) • x := by simp [sub_smul]
  simp_rw [h, norm_smul, mul_pow]
  exact (source_square_integrable d σ).const_mul _

private theorem centre_displacement (σ : ℝ) (c : Signal d) :
    Integrable (fun x : Signal d => ‖c - x‖^2) (sourceLaw d σ) := by
  simpa [sub_eq_add_neg, add_comm] using LinearControl.integrable_source_affine_sq σ
    (-ContinuousLinearMap.id ℝ (Signal d)) c

private theorem saving_integrable (w : Weights n) (e : Fin n → Signal d) (σ m z t : ℝ)
    (i : Fin n) :
    Integrable ((plateaux e σ m t i).indicator (effortSaving w e σ z t i)) (sourceLaw d σ) :=
  (((affine_displacement σ (affineSlope σ t)).sub
    (centre_displacement σ (centres e σ z (observationScale t) i))).const_mul (w.mass i)).indicator
    (assigned_measurable e (fun _ => m) σ (observationScale t) i)

theorem expectedEffort_integrable (w : Weights n) (e : Fin n → Signal d) (σ m z t : ℝ) :
    Integrable (expectedEffort w e σ m z t) (sourceLaw d σ) := by
  rw [funext (expectedEffort_eq w e σ m z t)]
  exact (affine_displacement σ (affineSlope σ t)).sub
    (integrable_finsetSum _ (fun i _ => saving_integrable w e σ m z t i))

/-- Exact sender effort of the actual fractional policy, after integrating the Gaussian channel. -/
theorem channelEffort_eq (w : Weights n) (e : Fin n → Signal d) (σ m z r t : ℝ) :
    channelEffort σ (witness w e σ m z r t) = ∫ x, expectedEffort w e σ m z t x ∂sourceLaw d σ := by
  let p := witness w e σ m z r t
  let f : (Signal d × Signal d) × Signal d → ℝ≥0∞ := fun q =>
    ENNReal.ofReal (‖q.1.2 - q.1.1‖^2)
  have hf : Measurable f := by unfold f; fun_prop
  have h := actualLaw_lintegral_sender_noise σ p hf
  have hz (x u : Signal d) : (∫⁻ q, f ((x, u), q) * noiseLikelihood q) =
      ENNReal.ofReal (‖u - x‖^2) := by
    change (∫⁻ q : Signal d, ENNReal.ofReal (‖u-x‖^2) * noiseLikelihood q) = _
    rw [lintegral_const_mul _ (noiseLikelihood_measurable d), noiseLikelihood_integrates_to_one, mul_one]
  simp_rw [hz] at h
  have hh (x : Signal d) :
      (∫⁻ u, ENNReal.ofReal (‖u - x‖^2) ∂p.senderMarginal x) =
        ENNReal.ofReal (expectedEffort w e σ m z t x) := by
    have hm : Measurable (fun u : Signal d => ENNReal.ofReal (‖u - x‖^2)) := by fun_prop
    unfold NonSignalingPolicy.senderMarginal
    rw [lintegral_map hm measurable_fst]
    change (∫⁻ uv : Signal d × Signal d, ENNReal.ofReal (‖uv.1 - x‖^2) ∂
      jointMeasure (source e σ m t) (schedule w e σ z r t) (sender e σ z t)
        (receiver w e σ m z t) (x,0)) = _
    rw [expectedEffort, ENNReal.ofReal_sum_of_nonneg (fun _ _ =>
      mul_nonneg (senderMass_nonneg w _ _) (sq_nonneg _))]
    simp only [jointMeasure, lintegral_finsetSum_measure, lintegral_smul_measure, lintegral_dirac, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro u _
    rw [← Finset.sum_mul, jointWeight_sender, ENNReal.ofReal_mul (senderMass_nonneg w _ _)]
  simp_rw [hh] at h
  rw [← ofReal_integral_eq_lintegral_ofReal (expectedEffort_integrable w e σ m z t)
    (ae_of_all _ (expectedEffort_nonneg w e σ m z t))] at h
  exact (congrArg ENNReal.toReal h).trans
    (ENNReal.toReal_ofReal (integral_nonneg (expectedEffort_nonneg w e σ m z t)))

theorem effort_difference (w : Weights n) (e : Fin n → Signal d) (σ m z r t : ℝ) :
    affineEffort d σ t - channelEffort σ (witness w e σ m z r t) =
      ∑ i, w.mass i * senderImprovement σ (affineSlope σ t)
        (centres e σ z (observationScale t) i) (plateaux e σ m t i) := by
  rw [channelEffort_eq, affineEffort]
  simp_rw [expectedEffort_eq]
  rw [integral_sub (affine_displacement σ (affineSlope σ t))
    (integrable_finsetSum _ (fun i _ => saving_integrable w e σ m z t i)), sub_sub_cancel,
    integral_finsetSum _ (fun i _ => saving_integrable w e σ m z t i)]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have hs : MeasurableSet (plateaux e σ m t i) :=
    assigned_measurable e (fun _ => m) σ (observationScale t) i
  rw [integral_indicator hs]
  exact integral_const_mul _ _

theorem effort_gain_limit (w : Weights n) (e : Fin n → Signal d) (he : ∀ i, ‖e i‖ = 1)
    (hi : Function.Injective e) {σ m : ℝ} (hs : 1 / 2 < σ) (hm : 0 < m) (z r : ℝ) :
    Tendsto (fun t => (affineEffort d σ t - channelEffort σ (witness w e σ m z r t)) /
      rareMassScale σ t) cheapLimit (𝓝 ((∑ i, w.mass i) * effortLimit σ m z)) := by
  have H (i : Fin n) (_ : i ∈ Finset.univ) :=
    (senderImprovement_limit e (fun _ => m) hs he hi i hm z (affineSlope_limit σ)).const_mul (w.mass i)
  have h := tendsto_finsetSum Finset.univ H
  change Tendsto _ _ (𝓝 (∑ i, w.mass i * effortLimit σ m z)) at h
  rw [← Finset.sum_mul] at h
  apply h.congr
  intro t
  rw [effort_difference, Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => (mul_div_assoc ..).symm

end

end Journal.NSGain
