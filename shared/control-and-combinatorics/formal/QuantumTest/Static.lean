import Localization.Bounds

namespace Journal.QuantumTest

open Gaussian Comparison Journal.Localization MeasureTheory ProbabilityTheory Metric Set
open scoped ENNReal

set_option maxHeartbeats 800000
set_option maxRecDepth 2048

noncomputable section

variable {d : ℕ}

private def sliceLoss (A : Set (SenderMark d)) (z : Signal d × (Signal d × Signal d)) : ℝ≥0∞ :=
  (sliceEvent A univ).indicator (fun z => ENNReal.ofReal (‖z.2.1 - z.2.2‖ ^ 2)) z

private theorem sliceLoss_measurable {A : Set (SenderMark d)} (hA : MeasurableSet A) :
    Measurable (sliceLoss A) :=
  (show Measurable (fun z : Signal d × (Signal d × Signal d) =>
    ENNReal.ofReal (‖z.2.1 - z.2.2‖ ^ 2)) from by fun_prop).indicator
      (measurableSet_sliceEvent hA MeasurableSet.univ)

/-- Tracking for a fixed observation under the actual static kernel,
restricted to the given source–sender marks. -/
def staticTrackingOn (σ : ℝ) (p : NonSignalingPolicy d) (A : Set (SenderMark d)) (y : Signal d) : ℝ≥0∞ :=
  ∫⁻ z in sliceEvent A univ, ENNReal.ofReal (‖z.2.1 - z.2.2‖ ^ 2) ∂staticAt σ p y

theorem staticTrackingOn_eq_source (σ : ℝ) (p : NonSignalingPolicy d) (y : Signal d)
    {A : Set (SenderMark d)} (hA : MeasurableSet A) :
    staticTrackingOn σ p A y =
      ∫⁻ x, ∫⁻ uv in {uv | (x, uv.1) ∈ A}, ENNReal.ofReal (‖uv.1 - uv.2‖ ^ 2)
        ∂p.joint (x, y) ∂sourceLaw d σ := by
  unfold staticTrackingOn staticAt
  rw [← lintegral_indicator (measurableSet_sliceEvent hA MeasurableSet.univ)]
  change (∫⁻ z, sliceLoss A z ∂_) = _
  rw [Measure.lintegral_compProd (sliceLoss_measurable hA)]
  refine lintegral_congr fun x => ?_
  have hsec : MeasurableSet {uv : Signal d × Signal d | (x, uv.1) ∈ A} :=
    hA.preimage (measurable_const.prodMk measurable_fst)
  rw [Kernel.comap_apply, ← lintegral_indicator hsec]
  refine lintegral_congr fun uv => ?_
  by_cases hu : (x, uv.1) ∈ A
  · rw [sliceLoss, indicator_of_mem (show (x, uv) ∈ sliceEvent A univ from ⟨hu, mem_univ _⟩),
      indicator_of_mem (show uv ∈ {uv | (x, uv.1) ∈ A} from hu)]
  · rw [sliceLoss, indicator_of_notMem (show (x, uv) ∉ sliceEvent A univ from fun h => hu h.1),
      indicator_of_notMem (show uv ∉ {uv | (x, uv.1) ∈ A} from hu)]

/-- The static slice integral before Gaussian reweighting is the observation
integral of the fixed-observation tracking charge. -/
theorem static_tracking_lintegral (σ : ℝ) (p : NonSignalingPolicy d)
    {A : Set (SenderMark d)} {W : Set (Signal d)} (hA : MeasurableSet A) (hW : MeasurableSet W) :
    (∫⁻ y in W, staticTrackingOn σ p A y) =
      ∫⁻ s in staticEvent A W univ, ENNReal.ofReal (‖s.2.1 - s.2.2‖ ^ 2) ∂Comparison.staticLaw σ p := by
  let f : Transcript d → ℝ≥0∞ := fun s => ENNReal.ofReal (‖s.2.1 - s.2.2‖ ^ 2)
  let E := staticEvent A W univ
  have hE : MeasurableSet E := measurableSet_staticEvent hA hW MeasurableSet.univ
  have hf : Measurable f := by unfold f; fun_prop
  change _ = ∫⁻ s in E, f s ∂Comparison.staticLaw σ p
  rw [← lintegral_indicator hE, Comparison.staticLaw,
    Measure.lintegral_compProd (hf.indicator hE),
    lintegral_prod_symm' _ ((hf.indicator hE).lintegral_kernel_prod_right' (κ := p.joint)),
    ← lintegral_indicator hW]
  refine lintegral_congr fun y => ?_
  by_cases hy : y ∈ W
  · rw [indicator_of_mem hy, staticTrackingOn_eq_source σ p y hA]
    refine lintegral_congr fun x => ?_
    have hsec : MeasurableSet {uv : Signal d × Signal d | (x, uv.1) ∈ A} :=
      hA.preimage (measurable_const.prodMk measurable_fst)
    rw [← lintegral_indicator hsec]
    refine lintegral_congr fun uv => ?_
    by_cases hA' : (x, uv.1) ∈ A
    · rw [indicator_of_mem (show uv ∈ {uv | (x, uv.1) ∈ A} from hA'),
        indicator_of_mem (show ((x, y), uv) ∈ E from ⟨hy, hA', mem_univ _⟩)]
    · rw [indicator_of_notMem (show uv ∉ {uv | (x, uv.1) ∈ A} from hA'),
        indicator_of_notMem (show ((x, y), uv) ∉ E from fun h => hA' h.2.1)]
  · rw [indicator_of_notMem hy, ← lintegral_zero]
    refine lintegral_congr fun x => ?_
    rw [← lintegral_zero]
    refine lintegral_congr fun uv => ?_
    rw [indicator_of_notMem (show ((x, y), uv) ∉ E from fun h => hy h.1)]

/-- A common lower bound for the physical likelihood on a sender/observation
region compares the static tracking charge directly with discarded tracking. -/
theorem static_tracking_mul_floor_le (σ a h : ℝ) (p : NonSignalingPolicy d)
    {A : Set (SenderMark d)} {W : Set (Signal d)} (hA : MeasurableSet A) (hW : MeasurableSet W)
    (hD : A ⊆ Localization.discarded a h) {L : ℝ}
    (hnoise : ∀ m ∈ A, ∀ y ∈ W, ‖y - m.2‖ ≤ L) :
    gaussianFloor d L * (∫⁻ y in W, staticTrackingOn σ p A y) ≤
      Localization.discardedTracking σ a h p := by
  let f : Transcript d → ℝ≥0∞ := fun s => ENNReal.ofReal (‖s.2.1 - s.2.2‖ ^ 2)
  let E := staticEvent A W univ
  let ℓ : Transcript d → ℝ≥0∞ := fun s => noiseLikelihood (s.1.2 - s.2.1)
  have hf : Measurable f := by unfold f; fun_prop
  have hℓ : Measurable ℓ := (noiseLikelihood_measurable d).comp (by fun_prop)
  have hE : MeasurableSet E := measurableSet_staticEvent hA hW MeasurableSet.univ
  have hED : E ⊆ (retained a h)ᶜ := by
    intro s hs
    have hm : senderMark s ∈ A := hs.2.1
    have hd : senderMark s ∈ Localization.discarded a h := hD hm
    change h < ‖s.2.1 - a • s.1.1‖ at hd
    change ¬ ‖s.2.1 - a • s.1.1‖ ≤ h
    exact not_le_of_gt hd
  rw [static_tracking_lintegral σ p hA hW]
  change gaussianFloor d L * (∫⁻ s in E, f s ∂Comparison.staticLaw σ p) ≤ _
  calc
    _ = ∫⁻ s in E, gaussianFloor d L * f s ∂Comparison.staticLaw σ p :=
      (lintegral_const_mul _ hf).symm
    _ ≤ ∫⁻ s in E, ℓ s * f s ∂Comparison.staticLaw σ p := by
      apply setLIntegral_mono' hE
      intro s hs
      exact mul_le_mul_left (gaussianFloor_le_likelihood (hnoise _ hs.2.1 _ hs.1)) _
    _ = ∫⁻ s in E, f s ∂actualLaw σ p := by
      rw [← law_actual, law, restrict_withDensity hE]
      change _ = ∫⁻ s, f s ∂((Comparison.staticLaw σ p).restrict E).withDensity ℓ
      rw [lintegral_withDensity_eq_lintegral_mul _ hℓ hf]
      rfl
    _ ≤ _ := lintegral_mono_set hED

theorem staticTrackingOn_mono (σ : ℝ) (p : NonSignalingPolicy d) (y : Signal d)
    {A B : Set (SenderMark d)} (hAB : A ⊆ B) :
    staticTrackingOn σ p A y ≤ staticTrackingOn σ p B y :=
  lintegral_mono_set (fun _ hz => ⟨hAB hz.1, hz.2⟩)

theorem staticTrackingOn_union (σ : ℝ) (p : NonSignalingPolicy d) (y : Signal d)
    {A B : Set (SenderMark d)} (hB : MeasurableSet B)
    (hdis : Disjoint A B) :
    staticTrackingOn σ p (A ∪ B) y = staticTrackingOn σ p A y + staticTrackingOn σ p B y := by
  have he : sliceEvent (A ∪ B) (univ : Set (Signal d)) = sliceEvent A univ ∪ sliceEvent B univ := by
    ext z
    simp [sliceEvent]
  have hdis' : Disjoint (sliceEvent A univ) (sliceEvent B univ) :=
    Set.disjoint_left.mpr fun _ hs ht => Set.disjoint_left.mp hdis hs.1 ht.1
  unfold staticTrackingOn
  rw [he, lintegral_union (measurableSet_sliceEvent hB MeasurableSet.univ) hdis']

end

end Journal.QuantumTest
