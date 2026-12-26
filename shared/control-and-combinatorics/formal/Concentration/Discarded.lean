import Concentration.Policy
import Localization.Bounds

namespace Journal.Concentration

open Gaussian MeasureTheory Set
open scoped ENNReal

variable {d : ℕ}

/-- A deterministic source component inside the discarded sender region
uses at most the physical tracking budget on that region. -/
theorem sourceTracking_le_discardedTracking (σ a h : ℝ) (p : DeterministicPolicy d)
    {S : Set (Signal d)} (hS : MeasurableSet S)
    (hsub : ∀ x ∈ S, h < ‖p.sender x - a • x‖) :
    sourceTracking σ p S ≤ Localization.discardedTracking σ a h p.toNonSignaling := by
  let W : Set (Transcript d) := {q | q.1.1 ∈ S}
  let D : Set (Transcript d) := (Comparison.retained a h)ᶜ
  let f : Transcript d → ℝ≥0∞ := fun q => ENNReal.ofReal (‖q.2.1 - q.2.2‖ ^ 2)
  have hW : MeasurableSet W := hS.preimage (measurable_fst.comp measurable_fst)
  have hD : MeasurableSet D := (Comparison.measurableSet_retained a h).compl
  have hf : Measurable f := by unfold f; fun_prop
  change (∫⁻ q in W, f q ∂actualLaw σ p.toNonSignaling) ≤
    ∫⁻ q in D, f q ∂actualLaw σ p.toNonSignaling
  rw [← lintegral_indicator hW, ← lintegral_indicator hD,
    p.actualLaw_lintegral σ (hf.indicator hW), p.actualLaw_lintegral σ (hf.indicator hD)]
  apply lintegral_mono
  intro x
  apply lintegral_mono
  intro y
  let q : Transcript d := ((x, y), (p.sender x, p.receiver y))
  change _ * W.indicator f q ≤ _ * D.indicator f q
  apply mul_le_mul_of_nonneg_left _ zero_le
  by_cases hx : x ∈ S
  · have hw : q ∈ W := hx
    have hd : q ∈ D := fun hq => (not_le_of_gt (hsub x hx)) hq
    rw [indicator_of_mem hw, indicator_of_mem hd]
  · exact (indicator_of_notMem (show q ∉ W from hx) f).le.trans zero_le

end Journal.Concentration
