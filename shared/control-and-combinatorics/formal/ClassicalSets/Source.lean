import Profitable.Events
import Replacement.Physical
import Concentration.Policy
import Gaussian.RetainedCost
import Coarse.Source

namespace Journal.ClassicalSets

open Gaussian Comparison Coarse Profitable MeasureTheory Set Filter
open scoped ENNReal RealInnerProductSpace

set_option maxHeartbeats 850000
set_option maxRecDepth 2048

noncomputable section

variable {d : ℕ}

/-- Restrict the common retained sender region to the graph of the
deterministic encoder. -/
def retainedSource (σ η ε t : ℝ) (p : DeterministicPolicy d) : Set (Signal d) :=
  {x | (x, p.sender x) ∈ retainedMark d σ η ε t}

theorem retainedSource_measurable (σ η ε t : ℝ) (p : DeterministicPolicy d) :
    MeasurableSet (retainedSource σ η ε t p) :=
  (retainedMark_measurable d σ η ε t).preimage (measurable_id.prodMk p.sender_measurable)

/-- The physical law of a deterministic policy is concentrated on the
graph of its sender action over the source coordinate. -/
theorem actual_sender_eq (σ : ℝ) (p : DeterministicPolicy d) :
    ∀ᵐ s ∂actualLaw σ p.toNonSignaling, s.2.1 = p.sender s.1.1 := by
  let E : Set (SenderMark d) := {m | m.2 = p.sender m.1}
  let g (x : Signal d) : SenderMark d := (x, p.sender x)
  have hE : MeasurableSet E :=
    measurableSet_eq_fun measurable_snd (p.sender_measurable.comp measurable_fst)
  have hg : Measurable g := measurable_id.prodMk p.sender_measurable
  have hmap : (actualLaw σ p.toNonSignaling).map senderMark = (sourceLaw d σ).map g :=
    Replacement.actualLaw_map_source_sender σ p
  have he : ∀ᵐ m ∂(sourceLaw d σ).map g, m ∈ E :=
    (ae_map_iff hg.aemeasurable hE).2 (ae_of_all _ fun _ => rfl)
  rw [← hmap] at he
  exact (ae_map_iff measurable_senderMark.aemeasurable hE).1 he

theorem retainedEvent_ae_eq_source (σ η ε t : ℝ) (p : DeterministicPolicy d) :
    retainedEvent d σ η ε t =ᵐ[actualLaw σ p.toNonSignaling]
      {s : Transcript d | s.1.1 ∈ retainedSource σ η ε t p} := by
  filter_upwards [actual_sender_eq σ p] with s hs
  change (s.1.1, s.2.1) ∈ retainedMark d σ η ε t ↔
    (s.1.1, p.sender s.1.1) ∈ retainedMark d σ η ε t
  rw [hs]

theorem retainedEvent_restrict_eq_source (σ η ε t : ℝ) (p : DeterministicPolicy d) :
    (actualLaw σ p.toNonSignaling).restrict (retainedEvent d σ η ε t) =
      (actualLaw σ p.toNonSignaling).restrict
        {s : Transcript d | s.1.1 ∈ retainedSource σ η ε t p} :=
  Measure.restrict_congr_set (retainedEvent_ae_eq_source σ η ε t p)

theorem retained_source_mass_eq (σ η ε t : ℝ) (p : DeterministicPolicy d) :
    (sourceLaw d σ).real (retainedSource σ η ε t p) =
      (actualLaw σ p.toNonSignaling).real (retainedEvent d σ η ε t) := by
  let f : Transcript d → Signal d := fun s => s.1.1
  have hf : Measurable f := measurable_fst.comp measurable_fst
  have hmap : (actualLaw σ p.toNonSignaling).map f = sourceLaw d σ :=
    Coarse.actual_map_source σ p.toNonSignaling
  unfold Measure.real
  rw [← hmap, Measure.map_apply hf (retainedSource_measurable σ η ε t p),
    measure_congr (retainedEvent_ae_eq_source σ η ε t p)]
  rfl

theorem retained_source_mass_le (σ η ε t : ℝ) (p : DeterministicPolicy d) :
    (sourceLaw d σ).real (retainedSource σ η ε t p) ≤ discardedProbability σ t p.toNonSignaling := by
  rw [retained_source_mass_eq]
  exact measureReal_mono
    (fun _ hs => (mem_profitableEvent.mp (mem_retainedEvent.mp hs).1).1) (measure_ne_top _ _)

theorem retained_effort_eq (σ η ε t : ℝ) (p : DeterministicPolicy d) :
    t * (∫ s in retainedEvent d σ η ε t, physicalPotential s ∂actualLaw σ p.toNonSignaling) =
      Replacement.effortGain σ t p.sender (retainedSource σ η ε t p) := by
  unfold physicalPotential
  rw [retainedEvent_restrict_eq_source σ η ε t p]
  exact (Replacement.effortGain_eq_actual σ t p (retainedSource_measurable σ η ε t p)).symm

theorem retained_tracking_lintegral_eq (σ η ε t : ℝ) (p : DeterministicPolicy d) :
    (∫⁻ s in retainedEvent d σ η ε t, ENNReal.ofReal (‖s.2.1 - s.2.2‖ ^ 2)
      ∂actualLaw σ p.toNonSignaling) =
      Concentration.sourceTracking σ p (retainedSource σ η ε t p) := by
  unfold Concentration.sourceTracking
  rw [retainedEvent_restrict_eq_source σ η ε t p]

/-- The real tracking integral in the cost inequality is the finite
source tracking term. -/
theorem retained_tracking_eq (σ η ε t : ℝ) (p : DeterministicPolicy d)
    (hm : FiniteActionMoments σ p.toNonSignaling) :
    (∫ s in retainedEvent d σ η ε t, ‖s.2.1 - s.2.2‖ ^ 2 ∂actualLaw σ p.toNonSignaling) =
      (Concentration.sourceTracking σ p (retainedSource σ η ε t p)).toReal := by
  have hi : Integrable (fun s : Transcript d => ‖s.2.1 - s.2.2‖ ^ 2) (actualLaw σ p.toNonSignaling) :=
    ((actual_memLp_outputs σ p.toNonSignaling hm).1.sub
      (actual_memLp_outputs σ p.toNonSignaling hm).2).integrable_norm_pow (by decide : 2 ≠ 0)
  rw [← retained_tracking_lintegral_eq σ η ε t p,
    ← ofReal_integral_eq_lintegral_ofReal hi.restrict (ae_of_all _ fun _ => sq_nonneg _),
    ENNReal.toReal_ofReal (integral_nonneg fun _ => sq_nonneg _)]

/-- Pointwise positivity and discard membership of the retained source. -/
theorem retained_source_discarded_pos {σ η ε t : ℝ} {p : DeterministicPolicy d}
    {x : Signal d} (hx : x ∈ retainedSource σ η ε t p) :
    observationScale t / 4 < ‖p.sender x - affineSlope σ t • x‖ ∧
      η * observationScale t ≤ ‖x‖ ∧ 0 < zeroGain (p.sender x) x := by
  let s : Transcript d := ((x, 0), (p.sender x, 0))
  have hs : s ∈ retainedEvent d σ η ε t := by
    change (x, p.sender x) ∈ retainedMark d σ η ε t
    exact hx
  have h := (mem_profitableEvent (σ := σ) (η := η) (t := t) (s := s)).mp
    ((mem_retainedEvent (σ := σ) (η := η) (ε := ε) (t := t) (s := s)).mp hs).1
  have he : zeroGain (p.sender x) x = effortPotential (senderMark s) :=
    Replacement.zeroGain_eq_inner (p.sender x) x
  refine ⟨(mem_discarded_iff (affineSlope σ t) (observationScale t / 4) s).mp h.1, h.2.1, ?_⟩
  rw [he]
  exact h.2.2

/-- The radial and projection bounds hold pointwise in the retained
deterministic source region. -/
theorem retained_source_scaled_geometry {σ η ε t : ℝ} {p : DeterministicPolicy d}
    {x : Signal d} (hR : 0 < observationScale t) (hx : x ∈ retainedSource σ η ε t p) :
    signalRadius σ / 2 - ε ≤ ‖x‖ / observationScale t ∧
    ‖x‖ / observationScale t ≤ signalRadius σ / 2 + ε ∧
    signalRadius σ - 3 * ε ≤ ‖p.sender x‖ / observationScale t ∧
    ‖p.sender x‖ / observationScale t < signalRadius σ + 2 * ε ∧
    signalRadius σ / 2 - 3 * ε / 2 <
      ⟪x, p.sender x⟫ / (observationScale t * ‖p.sender x‖) ∧
    ⟪x, p.sender x⟫ / (observationScale t * ‖p.sender x‖) ≤ signalRadius σ / 2 + ε := by
  let s : Transcript d := ((x, 0), (p.sender x, 0))
  have hs : s ∈ retainedEvent d σ η ε t := by
    change (x, p.sender x) ∈ retainedMark d σ η ε t
    exact hx
  exact retainedEvent_scaled_geometry (σ := σ) (η := η) (ε := ε) (t := t) (s := s) hR hs

end

end Journal.ClassicalSets
