import OuterSource.Posterior
import Gaussian.MassLower

namespace Journal.OuterSource

open Gaussian Gaussian.Threshold Comparison Posterior Filter MeasureTheory Set
open scoped ENNReal Topology

set_option maxRecDepth 4096
set_option maxHeartbeats 1100000

noncomputable section

variable {d : ℕ}

private def outerRegion (η M R : ℝ) : Set (Signal d × ReceiverMark d) :=
  {z | η * R ≤ ‖z.1‖ ∧ ‖z.2.1‖ ≤ M * R}

/-- The large-source event with the observation restricted to a bounded scaled ball. -/
def outerEvent (d : ℕ) (η M R : ℝ) : Set (Transcript d) :=
  {s | η * R ≤ ‖s.1.1‖ ∧ ‖s.1.2‖ ≤ M * R}

private theorem outerRegion_measurable (η M R : ℝ) :
    MeasurableSet (outerRegion (d := d) η M R) :=
  (measurableSet_le measurable_const measurable_fst.norm).inter
    (measurableSet_le (measurable_fst.comp measurable_snd).norm measurable_const)

theorem outerEvent_measurable (d : ℕ) (η M R : ℝ) :
    MeasurableSet (outerEvent d η M R) :=
  measurable_receiverTranscript (outerRegion_measurable η M R)

/-- On the stated event the posterior source comes from the indicated standard
Gaussian tail. This comparison holds uniformly for every receiver kernel. -/
theorem affine_receiver_setLIntegral_le (σ a η M R : ℝ) (p : NonSignalingPolicy d)
    (hσ : 0 < σ) (hR : 0 ≤ R) (ha : σ^2 * |a| * M ≤ η/2)
    {g : ReceiverMark d → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ s in outerEvent d η M R, g (receiverMark s) ∂law σ p (affineAction a)) ≤
      sourceLaw d 1 {z | (η/(2*σ))*R ≤ ‖z‖} *
        ∫⁻ s, g (receiverMark s) ∂law σ p (affineAction a) := by
  classical
  let A : Set (Signal d) := {z | (η/(2*σ))*R ≤ ‖z‖}
  let F : Signal d × ReceiverMark d → ℝ≥0∞ :=
    (outerRegion η M R).indicator (fun z => g z.2)
  have hA : MeasurableSet A := measurableSet_le measurable_const measurable_id.norm
  have hF : Measurable F := (hg.comp measurable_snd).indicator (outerRegion_measurable _ _ _)
  have hfst :
      (∫⁻ s in outerEvent d η M R, g (receiverMark s) ∂law σ p (affineAction a)) =
        ∫⁻ s, F (receiverTranscript s) ∂law σ p (affineAction a) := by
    rw [← lintegral_indicator (outerEvent_measurable d η M R)]
    apply lintegral_congr
    intro s
    by_cases hs : s ∈ outerEvent d η M R
    · unfold F
      rw [Set.indicator_of_mem hs,
        Set.indicator_of_mem (show receiverTranscript s ∈ outerRegion η M R from hs)]
      rfl
    · unfold F
      rw [Set.indicator_of_notMem hs,
        Set.indicator_of_notMem (show receiverTranscript s ∉ outerRegion η M R from hs)]
  have hfull :
      (∫⁻ s, g (receiverMark s) ∂law σ p (affineAction a)) =
        ∫⁻ r, ENNReal.ofReal (observationPDF (a*σ) r.1) * g r ∂receiverBase p := by
    have h := affine_lintegral_posterior σ a p (hg.comp measurable_snd)
    change (∫⁻ s, g (receiverMark s) ∂law σ p (affineAction a)) =
      ∫⁻ r, ENNReal.ofReal (observationPDF (a*σ) r.1) *
        (∫⁻ _z, g r ∂sourceLaw d 1) ∂receiverBase p at h
    simpa only [lintegral_const, measure_univ, mul_one] using h
  have hpt (r : ReceiverMark d) :
      (∫⁻ z, F (updateSource σ a r.1 z, r) ∂sourceLaw d 1) ≤ sourceLaw d 1 A * g r := by
    calc
      _ ≤ ∫⁻ z, A.indicator (fun _ => (1 : ℝ≥0∞)) z * g r ∂sourceLaw d 1 := by
        refine lintegral_mono fun z => ?_
        by_cases hz : (updateSource σ a r.1 z, r) ∈ outerRegion η M R
        · have hz' : η * R ≤ ‖updateSource σ a r.1 z‖ ∧ ‖r.1‖ ≤ M*R := hz
          have hzA : z ∈ A := posterior_event_subset hσ hR ha hz'.2 hz'.1
          unfold F
          rw [Set.indicator_of_mem hz, Set.indicator_of_mem hzA, one_mul]
        · unfold F
          rw [Set.indicator_of_notMem hz]
          exact zero_le
      _ = _ := by
        rw [lintegral_mul_const _ (measurable_const.indicator hA)]
        exact congrArg (fun x : ℝ≥0∞ => x * g r) (lintegral_indicator_one (μ := sourceLaw d 1) hA)
  rw [hfst, affine_lintegral_posterior σ a p hF, hfull]
  rw [← lintegral_const_mul' _ _ (measure_ne_top (sourceLaw d 1) _)]
  refine lintegral_mono fun r => ?_
  rw [mul_left_comm]
  gcongr
  exact hpt r

/-- Power decay for every nonnegative measurable receiver test. The constants
and the eventual tariff range are independent of the strategy and test. -/
theorem affine_receiver_setLIntegral_eventually_le (d : ℕ) {σ η M : ℝ}
    (hσ : 0 < σ) (hη : 0 < η) (_hM : 0 < M) :
    ∃ C > (0 : ℝ), ∃ ν > (0 : ℝ), ∀ᶠ t in cheapLimit,
      ∀ (p : NonSignalingPolicy d) (g : ReceiverMark d → ℝ≥0∞), Measurable g →
        (∫⁻ s in outerEvent d η M (observationScale t), g (receiverMark s)
          ∂law σ p (affineAction (affineSlope σ t))) ≤
          ENNReal.ofReal (C * t^ν) *
            ∫⁻ s, g (receiverMark s) ∂law σ p (affineAction (affineSlope σ t)) := by
  obtain ⟨ρ, hρ, C, hC, htail⟩ := standard_tail_exp_bound d
  let ν := 2 * ρ * (η/(2*σ))^2
  have hν : 0 < ν := by unfold ν; positivity
  refine ⟨C, hC, ν, hν, ?_⟩
  have hs := (((affineSlope_zero_limit σ).abs.const_mul (σ^2)).mul_const M)
  simp only [abs_zero, mul_zero, zero_mul] at hs
  have hsmall := hs.eventually (Iio_mem_nhds (half_pos hη))
  have ht0 : ∀ᶠ t in cheapLimit, 0 < t ∧ t < 1 :=
    eventually_cheapLimit_iff.mpr ⟨1, zero_lt_one, fun _ ht ht1 => ⟨ht, ht1⟩⟩
  filter_upwards [ht0, hsmall] with t ht ha
  intro p g hg
  let R := observationScale t
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  have ha' : σ^2 * |affineSlope σ t| * M < η/2 := ha
  have hb : 0 ≤ (η/(2*σ))*R := by positivity
  have hpow : Real.exp (-(ρ * ((η/(2*σ))*R)^2)) = t^ν := by
    rw [← tariff_observationScale ht.1 ht.2.le]
    rw [tariff, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
    change Real.exp (-(ρ * ((η/(2*σ))*R)^2)) = Real.exp (-(R^2) / 2 * ν)
    congr 1
    unfold ν
    ring
  have ht' := htail ((η/(2*σ))*R) hb
  rw [hpow] at ht'
  refine (affine_receiver_setLIntegral_le σ (affineSlope σ t) η M R p hσ hR ha'.le hg).trans ?_
  gcongr

/-- The same uniform comparison for the Bochner square loss of the physical
receiver offset. Integrability of the full square also covers the restriction. -/
theorem affine_receiverOffset_sq_eventually_le (d : ℕ) {σ η M : ℝ}
    (hσ : 0 < σ) (hη : 0 < η) (hM : 0 < M) :
    ∃ C > (0 : ℝ), ∃ ν > (0 : ℝ), ∀ᶠ t in cheapLimit,
      ∀ (p : NonSignalingPolicy d) (β : ℝ),
        Integrable (fun s => ‖receiverOffset β s‖^2) (law σ p (affineAction (affineSlope σ t))) →
          (∫ s in outerEvent d η M (observationScale t), ‖receiverOffset β s‖^2
              ∂law σ p (affineAction (affineSlope σ t))) ≤
            C * t^ν * ∫ s, ‖receiverOffset β s‖^2 ∂law σ p (affineAction (affineSlope σ t)) := by
  obtain ⟨C, hC, ν, hν, h⟩ := affine_receiver_setLIntegral_eventually_le d hσ hη hM
  refine ⟨C, hC, ν, hν, ?_⟩
  have ht0 : ∀ᶠ t in cheapLimit, 0 < t :=
    eventually_cheapLimit_iff.mpr ⟨1, zero_lt_one, fun _ ht _ => ht⟩
  filter_upwards [ht0, h] with t ht htest
  intro p β hi
  let g : ReceiverMark d → ℝ≥0∞ := fun r => ENNReal.ofReal (‖r.2 - β • r.1‖^2)
  have hg : Measurable g := by unfold g; fun_prop
  have H := htest p g hg
  let μ := law σ p (affineAction (affineSlope σ t))
  let A := outerEvent d η M (observationScale t)
  let f : Transcript d → ℝ := fun s => ‖receiverOffset β s‖^2
  have hf (s : Transcript d) : 0 ≤ f s := sq_nonneg _
  have hCt : 0 ≤ C * t^ν := mul_nonneg hC.le (Real.rpow_nonneg ht.le _)
  change (∫⁻ s in A, ENNReal.ofReal (f s) ∂μ) ≤ ENNReal.ofReal (C*t^ν) *
    (∫⁻ s, ENNReal.ofReal (f s) ∂μ) at H
  rw [← ofReal_integral_eq_lintegral_ofReal hi.restrict (ae_of_all _ hf),
    ← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hf), ← ENNReal.ofReal_mul hCt] at H
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hCt (integral_nonneg hf))).mp H

/-- The bounded policies in the uniform converse automatically have the
second moment required by the real-valued comparison. -/
theorem affine_receiverOffset_sq_eventually_le_of_receiverBound (d : ℕ) {σ η M : ℝ}
    (hσ : 0 < σ) (hη : 0 < η) (hM : 0 < M) :
    ∃ C > (0 : ℝ), ∃ ν > (0 : ℝ), ∀ᶠ t in cheapLimit,
      ∀ (p : NonSignalingPolicy d) (β B : ℝ), ReceiverBound p B →
        (∫ s in outerEvent d η M (observationScale t), ‖receiverOffset β s‖^2
            ∂law σ p (affineAction (affineSlope σ t))) ≤
          C * t^ν * ∫ s, ‖receiverOffset β s‖^2 ∂law σ p (affineAction (affineSlope σ t)) := by
  obtain ⟨C, hC, ν, hν, h⟩ := affine_receiverOffset_sq_eventually_le d hσ hη hM
  refine ⟨C, hC, ν, hν, ?_⟩
  filter_upwards [h] with t ht
  intro p β B hB
  have hm := (Journal.ComparisonBound.receiverOffset_moments_of_static_bound
    σ (affineSlope σ t) β 0 B p le_rfl (hB.static σ)).2
  exact ht p β (hm.integrable_norm_pow (by decide))

end

#print axioms affine_receiver_setLIntegral_eventually_le
#print axioms affine_receiverOffset_sq_eventually_le
#print axioms affine_receiverOffset_sq_eventually_le_of_receiverBound

end Journal.OuterSource
