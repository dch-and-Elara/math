import Gaussian.Retention
import Profitable.Events

namespace Journal.SectorGrid

open Gaussian Profitable MeasureTheory Set
open scoped ENNReal

noncomputable section

variable {d : ℕ}

/-- The transmitted signal in the coordinates used for the sector partition. -/
def scaledSender (t : ℝ) (q : Transcript d) : Signal d :=
  (observationScale t)⁻¹ • q.2.1

theorem scaledSender_measurable (d : ℕ) (t : ℝ) :
    Measurable (scaledSender (d := d) t) := by
  unfold scaledSender
  fun_prop

theorem physicalPotential_pos_of_mem_retained {σ η ε t : ℝ} {q : Transcript d}
    (hq : q ∈ retainedEvent d σ η ε t) : 0 < physicalPotential q := by
  rw [physicalPotential, Replacement.zeroGain_eq_inner]
  exact (mem_profitableEvent.mp (mem_retainedEvent.mp hq).1).2.2

theorem scaledSender_norm_le_of_mem_retained {σ η ε t : ℝ} (ht : 0 < t) (ht₁ : t < 1)
    (hε : ε < 1 / 8) {q : Transcript d} (hq : q ∈ retainedEvent d σ η ε t) :
    ‖scaledSender t q‖ ≤ signalRadius σ + 1 / 4 := by
  have hlog : 0 < Real.log (1 / t) :=
    Real.log_pos ((lt_div_iff₀ ht).2 (by simpa using ht₁))
  have hR : 0 < observationScale t := Real.sqrt_pos.2 (by linarith)
  have hu := (retainedEvent_scaled_geometry hR hq).2.2.2.1
  rw [scaledSender, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR), ← div_eq_inv_mul]
  linarith

/-- The real effort on a transcript event, before multiplying by the tariff. -/
def effortOn (σ : ℝ) (p : NonSignalingPolicy d) (G : Set (Transcript d)) : ℝ :=
  ∫ q in G, physicalPotential q ∂actualLaw σ p

/-- Positive physical potential on the actual retained transcripts, pushed
forward to the normalized transmitted signal. -/
def weightedSignalLaw (σ η ε t : ℝ) (p : NonSignalingPolicy d) : Measure (Signal d) :=
  (((actualLaw σ p).restrict (retainedEvent d σ η ε t)).withDensity
    (fun q => ENNReal.ofReal (physicalPotential q))).map (scaledSender t)

theorem weightedSignalLaw_finite (σ η ε t : ℝ) (p : NonSignalingPolicy d)
    (hp : FiniteActionMoments σ p) : IsFiniteMeasure (weightedSignalLaw σ η ε t p) := by
  have := isFiniteMeasure_withDensity_ofReal
    ((physicalPotential_integrable σ p hp).restrict (s := retainedEvent d σ η ε t)).hasFiniteIntegral
  unfold weightedSignalLaw
  exact Measure.isFiniteMeasure_map _ (scaledSender t)

theorem weightedSignalLaw_apply (σ η ε t : ℝ) (p : NonSignalingPolicy d)
    {A : Set (Signal d)} (hA : MeasurableSet A) :
    weightedSignalLaw σ η ε t p A =
      ∫⁻ q in retainedEvent d σ η ε t ∩ scaledSender t ⁻¹' A,
        ENNReal.ofReal (physicalPotential q) ∂actualLaw σ p := by
  have hf := scaledSender_measurable d t
  rw [weightedSignalLaw, Measure.map_apply hf hA, withDensity_apply _ (hA.preimage hf),
    Measure.restrict_restrict (hA.preimage hf), inter_comm]

theorem weightedSignalLaw_real_apply (σ η ε t : ℝ) (p : NonSignalingPolicy d)
    (hp : FiniteActionMoments σ p) {A : Set (Signal d)} (hA : MeasurableSet A) :
    (weightedSignalLaw σ η ε t p).real A =
      effortOn σ p (retainedEvent d σ η ε t ∩ scaledSender t ⁻¹' A) := by
  rw [Measure.real, weightedSignalLaw_apply σ η ε t p hA, effortOn]
  let E := retainedEvent d σ η ε t ∩ scaledSender t ⁻¹' A
  have hE : MeasurableSet E :=
    (retainedEvent_measurable d σ η ε t).inter (hA.preimage (scaledSender_measurable d t))
  have hnonneg : 0 ≤ᵐ[(actualLaw σ p).restrict E] (physicalPotential (d := d)) := by
    filter_upwards [ae_restrict_mem hE] with q hq
    exact (physicalPotential_pos_of_mem_retained hq.1).le
  exact (integral_eq_lintegral_of_nonneg_ae hnonneg
    (physicalPotential_integrable σ p hp).restrict.aestronglyMeasurable).symm

theorem weightedSignalLaw_real_univ (σ η ε t : ℝ) (p : NonSignalingPolicy d)
    (hp : FiniteActionMoments σ p) :
    (weightedSignalLaw σ η ε t p).real univ = effortOn σ p (retainedEvent d σ η ε t) := by
  rw [weightedSignalLaw_real_apply σ η ε t p hp MeasurableSet.univ, preimage_univ, inter_univ]

theorem weightedSignalLaw_support {σ η ε t : ℝ} (p : NonSignalingPolicy d)
    (ht : 0 < t) (ht₁ : t < 1) (hε : ε < 1 / 8) :
    weightedSignalLaw σ η ε t p {u | signalRadius σ + 1 / 4 < ‖u‖} = 0 := by
  have hA : MeasurableSet {u : Signal d | signalRadius σ + 1 / 4 < ‖u‖} :=
    measurableSet_lt measurable_const measurable_norm
  have hE : retainedEvent d σ η ε t ∩ scaledSender t ⁻¹'
      {u | signalRadius σ + 1 / 4 < ‖u‖} = ∅ := by
    apply eq_empty_iff_forall_notMem.2
    intro q hq
    exact (not_lt_of_ge (scaledSender_norm_le_of_mem_retained ht ht₁ hε hq.1)) hq.2
  rw [weightedSignalLaw_apply σ η ε t p hA, hE, setLIntegral_empty]

#print axioms physicalPotential_pos_of_mem_retained
#print axioms weightedSignalLaw_finite
#print axioms weightedSignalLaw_real_apply
#print axioms weightedSignalLaw_support

end
end Journal.SectorGrid
