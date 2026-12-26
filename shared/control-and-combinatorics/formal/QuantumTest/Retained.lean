import QuantumTest.Test
import Testing.Retained

namespace Journal.QuantumTest

open Gaussian Comparison Testing Journal.KernelBound MeasureTheory Filter Set Metric
open scoped ENNReal

noncomputable section

variable {d n : ℕ}

set_option maxHeartbeats 850000

private def retainedTraceCLM (F : QuantumMatrix n) : StateCoordinates n →L[ℝ] ℝ :=
  ({ toFun := fun A => tracePair A F
     map_add' := fun A B => tracePair_add_left A B F
     map_smul' := fun r A => tracePair_smul_left r A F } :
    StateCoordinates n →ₗ[ℝ] ℝ).toContinuousLinearMap

/-- Restoring the full source-bin probability gives the unnormalized Born
test integral on the selected sender event. -/
theorem retainedConditionalBin_weighted_trace (p : FiniteQuantumMeasurements d n)
    (μ : Measure (Signal d)) [IsFiniteMeasure μ] {W : Set (SenderMark d)}
    (hW : MeasurableSet W) (T : Set (Signal d)) (F : QuantumMatrix n) :
    μ.real T * tracePair (retainedConditionalBin p μ W T) F =
      ∫ x in T, tracePair (retainedAt p W x) F ∂μ := by
  by_cases hzero : μ.real T = 0
  · have hν : μ.restrict T = 0 := Measure.restrict_eq_zero.mpr
      ((measureReal_eq_zero_iff (measure_ne_top μ _)).mp hzero)
    rw [hzero, zero_mul, hν, integral_zero_measure]
  · unfold retainedConditionalBin
    rw [tracePair_smul_left, ← mul_assoc, mul_inv_cancel₀ hzero, one_mul]
    exact ((retainedTraceCLM F).integral_comp_comm
      (retainedAt_integrable p (μ.restrict T) hW)).symm

/-- Static loss on a source bin with source-dependent sender selection. -/
theorem staticTrackingOn_retained_bin_eq (σ : ℝ) (p : FiniteQuantumPolicy d n)
    (y : Signal d) {W : Set (SenderMark d)} {T : Set (Signal d)}
    (hW : MeasurableSet W) (hT : MeasurableSet T) :
    staticTrackingOn σ p.toNonSignaling (W ∩ Prod.fst ⁻¹' T) y =
      ∫⁻ x in T, staticCellTracking p x y (Prod.mk x ⁻¹' W) ∂sourceLaw d σ := by
  rw [staticTrackingOn_eq_source σ p.toNonSignaling y (hW.inter (hT.preimage measurable_fst)),
    ← lintegral_indicator hT]
  refine lintegral_congr fun x => ?_
  by_cases hx : x ∈ T
  · have he : {uv : Signal d × Signal d | (x, uv.1) ∈ W ∩ Prod.fst ⁻¹' T} =
        (Prod.mk x ⁻¹' W) ×ˢ univ := by
      ext uv
      simp [hx]
    rw [he, indicator_of_mem hx]
    rfl
  · have he : {uv : Signal d × Signal d | (x, uv.1) ∈ W ∩ Prod.fst ⁻¹' T} = ∅ := by
      ext uv
      simp [hx]
    simp only [he, indicator_of_notMem hx, Measure.restrict_empty, lintegral_zero_measure]

/-- The Born error charge for an arbitrary measurable sender selection inside
one source bin. The denominator is the full source-bin mass. -/
theorem retained_bin_test_error_le_staticTrackingOn (σ : ℝ) (p : FiniteQuantumPolicy d n)
    (y : Signal d) {A W : Set (SenderMark d)} {T U : Set (Signal d)}
    (hW : MeasurableSet W) (hT : MeasurableSet T) (hU : MeasurableSet U)
    (hsub : W ∩ Prod.fst ⁻¹' T ⊆ A) {δ : ℝ}
    (hsep : ∀ m ∈ W ∩ Prod.fst ⁻¹' T, ∀ v ∈ U, δ ≤ ‖m.2 - v‖ ^ 2) :
    ENNReal.ofReal (δ * (sourceLaw d σ).real T *
      tracePair (retainedConditionalBin p.toFiniteQuantumMeasurements (sourceLaw d σ) W T)
        (p.bob.outcome y U)) ≤ staticTrackingOn σ p.toNonSignaling A y := by
  let μ := sourceLaw d σ
  let F := p.bob.outcome y U
  let w (x : Signal d) : ℝ := tracePair (retainedAt p.toFiniteQuantumMeasurements W x) F
  have hwmeas : Measurable w :=
    (retainedTraceCLM F).measurable.comp (retainedAt_measurable p.toFiniteQuantumMeasurements hW)
  have hwint : Integrable w (μ.restrict T) :=
    (retainedTraceCLM F).integrable_comp (retainedAt_integrable p.toFiniteQuantumMeasurements _ hW)
  have hwpos (x : Signal d) : 0 ≤ w x :=
    tracePair_nonneg (retainedAt_posSemidef p.toFiniteQuantumMeasurements hW x) (p.bob.positive y U hU)
  refine le_trans ?_ (staticTrackingOn_mono σ p.toNonSignaling y hsub)
  rw [mul_assoc, retainedConditionalBin_weighted_trace p.toFiniteQuantumMeasurements μ hW T F]
  change ENNReal.ofReal (δ * (∫ x in T, w x ∂μ)) ≤ _
  rw [ENNReal.ofReal_mul' (integral_nonneg hwpos),
    ofReal_integral_eq_lintegral_ofReal hwint (ae_of_all _ hwpos),
    ← lintegral_const_mul _ hwmeas.ennreal_ofReal,
    staticTrackingOn_retained_bin_eq σ p y hW hT]
  apply setLIntegral_mono' hT
  intro x hx
  exact born_rectangle_tracking_lower p x y (measurable_prodMk_left hW) hU
    (fun u hu v hv => hsep (x, u) ⟨hu, hx⟩ v hv)

/-- Real-valued test error bound at a witness with the power-small static
tracking charge. -/
theorem retained_bin_test_error_le_rareMassScale_rpow (σ : ℝ) (p : FiniteQuantumPolicy d n)
    (y : Signal d) {A W : Set (SenderMark d)} {T U : Set (Signal d)} {t β : ℝ} (ht : 0 ≤ t)
    (htrack : staticTrackingOn σ p.toNonSignaling A y ≤ ENNReal.ofReal (rareMassScale σ t * t ^ β))
    (hW : MeasurableSet W) (hT : MeasurableSet T) (hU : MeasurableSet U)
    (hsub : W ∩ Prod.fst ⁻¹' T ⊆ A) {δ : ℝ}
    (hsep : ∀ m ∈ W ∩ Prod.fst ⁻¹' T, ∀ v ∈ U, δ ≤ ‖m.2 - v‖ ^ 2) :
    δ * (sourceLaw d σ).real T *
      tracePair (retainedConditionalBin p.toFiniteQuantumMeasurements (sourceLaw d σ) W T)
        (p.bob.outcome y U) ≤ rareMassScale σ t * t ^ β := by
  have hP : 0 ≤ rareMassScale σ t :=
    div_nonneg (ProbabilityTheory.gaussianPDFReal_nonneg _ _ _) (Real.sqrt_nonneg _)
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hP (Real.rpow_nonneg ht _))).mp
    ((retained_bin_test_error_le_staticTrackingOn σ p y hW hT hU hsub hsep).trans htrack)

end

end Journal.QuantumTest
