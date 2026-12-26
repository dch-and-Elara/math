import Testing.Retained
import Gaussian.QuantumBornMeasure
import Comparison.Law

namespace Journal.BinEffort

open Journal.Gaussian Journal.Comparison Journal.Testing MeasureTheory Set
open scoped ENNReal ComplexOrder Matrix.Norms.Elementwise

variable {d n : ℕ}

private theorem senderLaw_bin_apply (σ : ℝ) (p : FiniteQuantumPolicy d n)
    {W : Set (SenderMark d)} {T : Set (Signal d)}
    (hW : MeasurableSet W) (hT : MeasurableSet T) :
    senderLaw σ p.toNonSignaling (W ∩ Prod.fst ⁻¹' T) =
      ∫⁻ x in T, ENNReal.ofReal (Matrix.of (retainedAt p.toFiniteQuantumMeasurements W x)).trace.re
        ∂sourceLaw d σ := by
  rw [senderLaw, Measure.compProd_apply (hW.inter (hT.preimage measurable_fst)),
    ← lintegral_indicator hT]
  apply lintegral_congr
  intro x
  by_cases hx : x ∈ T
  · rw [indicator_of_mem hx, show Prod.mk x ⁻¹' (W ∩ Prod.fst ⁻¹' T) =
      Prod.mk x ⁻¹' W by ext u; simp [hx], senderKernel_apply]
    have hsection : MeasurableSet (Prod.mk x ⁻¹' W) := hW.preimage (by fun_prop)
    exact p.sender_marginal_apply x 0 hsection
  · rw [indicator_of_notMem hx, show Prod.mk x ⁻¹' (W ∩ Prod.fst ⁻¹' T) =
      ∅ by ext u; simp [hx], measure_empty]

/-- The conditional retained matrix is normalized by the probability of the
full source bin. Multiplying its real trace by that probability recovers the
physical probability of the retained sender event in the bin. -/
theorem retainedConditionalBin_trace_mul (σ : ℝ) (p : FiniteQuantumPolicy d n)
    {W : Set (SenderMark d)} {T : Set (Signal d)}
    (hW : MeasurableSet W) (hT : MeasurableSet T) (hp : 0 < (sourceLaw d σ).real T) :
    (sourceLaw d σ).real T *
        (retainedConditionalBin p.toFiniteQuantumMeasurements (sourceLaw d σ) W T).trace.re =
      (senderLaw σ p.toNonSignaling).real (W ∩ Prod.fst ⁻¹' T) := by
  let μ := sourceLaw d σ
  let A := retainedAt p.toFiniteQuantumMeasurements W
  let tr := bornPairing n (1 : QuantumMatrix n)
  have htr (M : QuantumMatrix n) : tr M = M.trace.re := by
    simp [tr]
  have htrA (x : Signal d) : tr (A x) = (Matrix.of (A x)).trace.re :=
    htr (Matrix.of (A x))
  have hA : Integrable A (μ.restrict T) :=
    (retainedAt_integrable p.toFiniteQuantumMeasurements μ hW).restrict
  have hpos (x : Signal d) : 0 ≤ tr (A x) :=
    bornPairing_nonneg Matrix.PosSemidef.one
      (retainedAt_posSemidef p.toFiniteQuantumMeasurements hW x)
  have htrace : (∫ x in T, tr (A x) ∂μ) = (Matrix.of (∫ x in T, A x ∂μ)).trace.re :=
    (tr.integral_comp_comm hA).trans (htr _)
  have hnormalize : μ.real T • retainedConditionalBin p.toFiniteQuantumMeasurements μ W T =
      Matrix.of (∫ x in T, A x ∂μ) := by
    unfold retainedConditionalBin
    rw [smul_smul, mul_inv_cancel₀ hp.ne', one_smul]
  calc
    μ.real T * (retainedConditionalBin p.toFiniteQuantumMeasurements μ W T).trace.re =
        (Matrix.of (∫ x in T, A x ∂μ)).trace.re := by
      simpa only [Matrix.trace_smul, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero] using
        congrArg (fun M : QuantumMatrix n => M.trace.re) hnormalize
    _ = ∫ x in T, tr (A x) ∂μ := htrace.symm
    _ = (senderLaw σ p.toNonSignaling).real (W ∩ Prod.fst ⁻¹' T) := by
      rw [Measure.real, senderLaw_bin_apply σ p hW hT]
      change (∫ x in T, tr (A x) ∂μ) =
        (∫⁻ x in T, ENNReal.ofReal (Matrix.of (A x)).trace.re ∂μ).toReal
      simp_rw [← htrA]
      rw [← ofReal_integral_eq_lintegral_ofReal (tr.integrable_comp hA) (ae_of_all _ hpos),
        ENNReal.toReal_ofReal (integral_nonneg hpos)]

/-- Under the physical law the source and sender action have the sender law. -/
theorem actualLaw_map_senderMark (σ : ℝ) (p : NonSignalingPolicy d) :
    (actualLaw σ p).map senderMark = senderLaw σ p := by
  rw [← law_actual]
  exact law_map_senderMark σ p measurable_snd

theorem retainedConditionalBin_trace_mul_actualLaw (σ : ℝ) (p : FiniteQuantumPolicy d n)
    {W : Set (SenderMark d)} {T : Set (Signal d)}
    (hW : MeasurableSet W) (hT : MeasurableSet T) (hp : 0 < (sourceLaw d σ).real T) :
    (sourceLaw d σ).real T *
        (retainedConditionalBin p.toFiniteQuantumMeasurements (sourceLaw d σ) W T).trace.re =
      (actualLaw σ p.toNonSignaling).real (senderMark ⁻¹' (W ∩ Prod.fst ⁻¹' T)) := by
  rw [retainedConditionalBin_trace_mul σ p hW hT hp, ← actualLaw_map_senderMark, Measure.real,
    Measure.map_apply measurable_senderMark (hW.inter (hT.preimage measurable_fst))]
  rfl

end Journal.BinEffort
