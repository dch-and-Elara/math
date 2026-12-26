import Testing.ActualMoments
import QuantumTest.Retained

namespace Journal.RareReadout

open Gaussian Testing QuantumTest Comparison Journal.Localization Journal.KernelBound
open MeasureTheory MeasureTheory.VectorMeasure ProbabilityTheory Set
open scoped ENNReal Matrix.Norms.Elementwise

noncomputable section

variable {d n : ℕ}

set_option maxHeartbeats 850000

/-- A fixed-observation integral over the selected source and sender marks. -/
def staticSliceIntegral (σ : ℝ) (p : NonSignalingPolicy d)
    (A : Set (SenderMark d)) (y : Signal d)
    (g : Signal d × (Signal d × Signal d) → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ z in sliceEvent A univ, g z ∂staticAt σ p y

theorem staticSliceIntegral_eq_source (σ : ℝ) (p : NonSignalingPolicy d) (y : Signal d)
    {A : Set (SenderMark d)} (hA : MeasurableSet A)
    {g : Signal d × (Signal d × Signal d) → ℝ≥0∞} (hg : Measurable g) :
    staticSliceIntegral σ p A y g =
      ∫⁻ x, ∫⁻ uv in {uv | (x, uv.1) ∈ A}, g (x, uv) ∂p.joint (x, y) ∂sourceLaw d σ := by
  let E := sliceEvent A (univ : Set (Signal d))
  have hE : MeasurableSet E := measurableSet_sliceEvent hA MeasurableSet.univ
  unfold staticSliceIntegral staticAt
  rw [← lintegral_indicator hE, Measure.lintegral_compProd (hg.indicator hE)]
  refine lintegral_congr fun x => ?_
  have hsec : MeasurableSet {uv : Signal d × Signal d | (x, uv.1) ∈ A} :=
    hA.preimage (measurable_const.prodMk measurable_fst)
  rw [Kernel.comap_apply, ← lintegral_indicator hsec]
  refine lintegral_congr fun uv => ?_
  by_cases hu : (x, uv.1) ∈ A
  · rw [indicator_of_mem (show (x, uv) ∈ E from ⟨hu, mem_univ _⟩),
      indicator_of_mem (show uv ∈ {uv | (x, uv.1) ∈ A} from hu)]
  · rw [indicator_of_notMem (show (x, uv) ∉ E from fun h => hu h.1),
      indicator_of_notMem (show uv ∉ {uv | (x, uv.1) ∈ A} from hu)]

private theorem staticSliceIntegral_retained_bin (σ : ℝ) (p : FiniteQuantumPolicy d n)
    (y : Signal d) {W : Set (SenderMark d)} {T : Set (Signal d)}
    (hW : MeasurableSet W) (hT : MeasurableSet T)
    {f : Signal d → ℝ} (hf : Measurable f) :
    staticSliceIntegral σ p.toNonSignaling (W ∩ Prod.fst ⁻¹' T) y
        (fun z => ENNReal.ofReal (f z.2.2)) =
      ∫⁻ x in T, ∫⁻ uv in (Prod.mk x ⁻¹' W) ×ˢ univ, ENNReal.ofReal (f uv.2)
        ∂p.joint (x, y) ∂sourceLaw d σ := by
  have hg : Measurable (fun z : Signal d × (Signal d × Signal d) =>
      ENNReal.ofReal (f z.2.2)) := hf.ennreal_ofReal.comp (by fun_prop)
  rw [staticSliceIntegral_eq_source σ p.toNonSignaling y
    (hW.inter (hT.preimage measurable_fst)) hg, ← lintegral_indicator hT]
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

/-- The retained bin's conditional operator moment, multiplied by the full
source-bin mass, equals its unnormalized static receiver integral. -/
theorem retained_bin_operatorMoment_eq_static (σ : ℝ) (p : FiniteQuantumPolicy d n)
    (y : Signal d) {W : Set (SenderMark d)} {T : Set (Signal d)}
    (hW : MeasurableSet W) (hT : MeasurableSet T) {f : Signal d → ℝ} (hf : Measurable f)
    (hf₀ : ∀ v, 0 ≤ f v) {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ v, f v ≤ C) :
    ENNReal.ofReal ((sourceLaw d σ).real T *
      tracePair (retainedConditionalBin p.toFiniteQuantumMeasurements (sourceLaw d σ) W T)
        (operatorMoment (p.bob.outcome y) f)) =
      staticSliceIntegral σ p.toNonSignaling (W ∩ Prod.fst ⁻¹' T) y
        (fun z => ENNReal.ofReal (f z.2.2)) := by
  let μ := sourceLaw d σ
  let F := operatorMoment (p.bob.outcome y) f
  let w (x : Signal d) : ℝ := tracePair (retainedAt p.toFiniteQuantumMeasurements W x) F
  have hwint : Integrable w (μ.restrict T) :=
    ((bornPairing n).flip F).integrable_comp
      (retainedAt_integrable p.toFiniteQuantumMeasurements _ hW)
  have habs (v : Signal d) : |f v| ≤ C := by rw [abs_of_nonneg (hf₀ v)]; exact hbound v
  have hcell (x : Signal d) :
      w x = ∫ v, f v ∂receiverOnCell p x y (Prod.mk x ⁻¹' W) :=
    receiver_cell_moment_actual p x y (measurable_prodMk_left hW) f hf hC habs
  have hwpos (x : Signal d) : 0 ≤ w x := by
    rw [hcell x]
    exact integral_nonneg hf₀
  rw [retainedConditionalBin_weighted_trace p.toFiniteQuantumMeasurements μ hW T F]
  change ENNReal.ofReal (∫ x in T, w x ∂μ) = _
  rw [ofReal_integral_eq_lintegral_ofReal hwint (ae_of_all _ hwpos),
    staticSliceIntegral_retained_bin σ p y hW hT hf]
  refine lintegral_congr fun x => ?_
  let ν := receiverOnCell p x y (Prod.mk x ⁻¹' W)
  let _ : IsFiniteMeasure ν := Measure.isFiniteMeasure_map _ _
  have hfint : Integrable f ν :=
    Integrable.of_bound hf.aestronglyMeasurable C
      (ae_of_all _ fun v => by simpa only [Real.norm_eq_abs] using habs v)
  rw [hcell x, ofReal_integral_eq_lintegral_ofReal hfint (ae_of_all _ hf₀)]
  change (∫⁻ v, ENNReal.ofReal (f v) ∂Measure.map Prod.snd
    ((p.joint (x, y)).restrict ((Prod.mk x ⁻¹' W) ×ˢ univ))) = _
  exact lintegral_map hf.ennreal_ofReal measurable_snd

/-- The mass charged to a source bin, including its sender selection. -/
def retainedBinMass (σ : ℝ) (p : FiniteQuantumMeasurements d n)
    (W : Set (SenderMark d)) (T : Set (Signal d)) : ℝ :=
  (sourceLaw d σ).real T * (retainedConditionalBin p (sourceLaw d σ) W T).trace.re

theorem retained_bin_static_mass (σ : ℝ) (p : FiniteQuantumPolicy d n)
    (y : Signal d) {W : Set (SenderMark d)} {T : Set (Signal d)}
    (hW : MeasurableSet W) (hT : MeasurableSet T) :
    (staticAt σ p.toNonSignaling y) (sliceEvent (W ∩ Prod.fst ⁻¹' T) univ) =
      ENNReal.ofReal (retainedBinMass σ p.toFiniteQuantumMeasurements W T) := by
  have hOne : operatorMoment (p.bob.outcome y) (fun _ => (1 : ℝ)) = 1 := by
    let ν : VectorMeasure (Signal d) (QuantumCoordinates n) := p.bob.outcome y
    let _ : IsFiniteMeasure ν.variation := matrixVectorMeasure_finiteVariation ν
    have h : (∫ᵛ v, (1 : ℝ) ∂•ν : QuantumCoordinates n) = (1 : ℝ) • ν univ := by
      rw [MeasureTheory.VectorMeasure.integral_const]
      rfl
    change (∫ᵛ v, (1 : ℝ) ∂•ν : QuantumCoordinates n) = (1 : QuantumMatrix n)
    rw [h, one_smul]
    exact p.toFiniteQuantumMeasurements.bob_total y
  have h := retained_bin_operatorMoment_eq_static σ p y hW hT
    (f := fun _ => 1) measurable_const (fun _ => zero_le_one)
    (C := 1) zero_le_one (fun _ => le_rfl)
  rw [hOne, tracePair, mul_one, staticSliceIntegral] at h
  simpa only [retainedBinMass, ENNReal.ofReal_one, setLIntegral_const, one_mul] using h.symm

end

end Journal.RareReadout
