import RareReadout.Moment
import Testing.Windows
import Clipping.Projection
import Window.Geometry

namespace Journal.RareReadout

open Gaussian Comparison Testing Journal.Localization Journal.KernelBound Journal.Window
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal RealInnerProductSpace

noncomputable section

variable {d n : ℕ}

set_option maxHeartbeats 250000

/-- Integrating the fixed-observation slices against volume recovers the
static transcript integral before reweighting by the Gaussian likelihood. -/
theorem staticSliceIntegral_lintegral (σ : ℝ) (p : NonSignalingPolicy d)
    {A : Set (SenderMark d)} {J : Set (Signal d)} (hA : MeasurableSet A) (hJ : MeasurableSet J)
    {F : Transcript d → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ y in J, staticSliceIntegral σ p A y (fun z => F ((z.1, y), z.2))) =
      ∫⁻ s in staticEvent A J univ, F s ∂Comparison.staticLaw σ p := by
  let E := staticEvent A J (univ : Set (Signal d))
  have hE : MeasurableSet E := measurableSet_staticEvent hA hJ MeasurableSet.univ
  change _ = ∫⁻ s in E, F s ∂Comparison.staticLaw σ p
  rw [← lintegral_indicator hE, Comparison.staticLaw,
    Measure.lintegral_compProd (hF.indicator hE),
    lintegral_prod_symm' _ ((hF.indicator hE).lintegral_kernel_prod_right' (κ := p.joint)),
    ← lintegral_indicator hJ]
  refine lintegral_congr fun y => ?_
  by_cases hy : y ∈ J
  · have hymeas : Measurable (fun z : Signal d × (Signal d × Signal d) =>
        F ((z.1, y), z.2)) := hF.comp (by fun_prop)
    rw [indicator_of_mem hy, staticSliceIntegral_eq_source σ p y hA hymeas]
    refine lintegral_congr fun x => ?_
    have hsec : MeasurableSet {uv : Signal d × Signal d | (x, uv.1) ∈ A} :=
      hA.preimage (measurable_const.prodMk measurable_fst)
    rw [← lintegral_indicator hsec]
    refine lintegral_congr fun uv => ?_
    by_cases hu : (x, uv.1) ∈ A
    · rw [indicator_of_mem (show uv ∈ {uv | (x, uv.1) ∈ A} from hu),
        indicator_of_mem (show ((x, y), uv) ∈ E from ⟨hy, hu, mem_univ _⟩)]
    · rw [indicator_of_notMem (show uv ∉ {uv | (x, uv.1) ∈ A} from hu),
        indicator_of_notMem (show ((x, y), uv) ∉ E from fun h => hu h.2.1)]
  · rw [indicator_of_notMem hy, ← lintegral_zero]
    refine lintegral_congr fun x => ?_
    rw [← lintegral_zero]
    refine lintegral_congr fun uv => ?_
    rw [indicator_of_notMem (show ((x, y), uv) ∉ E from fun h => hy h.1)]

/-- Physical tracking paid by the selected sender marks in the observation window. -/
def windowTrackingOn (σ : ℝ) (p : NonSignalingPolicy d)
    (A : Set (SenderMark d)) (J : Set (Signal d)) : ℝ≥0∞ :=
  ∫⁻ s in staticEvent A J univ, Testing.trackingLoss s ∂actualLaw σ p

/-- The weighted bin operator moment against a Gaussian centered at the mode. -/
def shiftedReadoutOn (σ : ℝ) (p : FiniteQuantumPolicy d n)
    (W : Set (SenderMark d)) (T J : Set (Signal d)) (c : Signal d)
    (f : Signal d → ℝ) : ℝ≥0∞ :=
  ∫⁻ y in J, noiseLikelihood (y - c) *
    ENNReal.ofReal ((sourceLaw d σ).real T *
      tracePair (retainedConditionalBin p.toFiniteQuantumMeasurements (sourceLaw d σ) W T)
        (operatorMoment (p.bob.outcome y) f))

private theorem shiftedReadoutOn_eq_static (σ : ℝ) (p : FiniteQuantumPolicy d n)
    {W : Set (SenderMark d)} {T J : Set (Signal d)}
    (hW : MeasurableSet W) (hT : MeasurableSet T) (hJ : MeasurableSet J)
    (c : Signal d) {f : Signal d → ℝ} (hf : Measurable f) (hf₀ : ∀ v, 0 ≤ f v)
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ v, f v ≤ C) :
    shiftedReadoutOn σ p W T J c f =
      ∫⁻ s in staticEvent (W ∩ Prod.fst ⁻¹' T) J univ,
        noiseLikelihood (s.1.2 - c) * ENNReal.ofReal (f s.2.2)
        ∂Comparison.staticLaw σ p.toNonSignaling := by
  have hA : MeasurableSet (W ∩ Prod.fst ⁻¹' T) := hW.inter (hT.preimage measurable_fst)
  have hℓ : Measurable (fun s : Transcript d => noiseLikelihood (s.1.2 - c)) :=
    (noiseLikelihood_measurable d).comp (by fun_prop)
  have hg : Measurable (fun z : Signal d × (Signal d × Signal d) =>
      ENNReal.ofReal (f z.2.2)) := hf.ennreal_ofReal.comp (by fun_prop)
  have hF : Measurable (fun s : Transcript d => noiseLikelihood (s.1.2 - c) *
      ENNReal.ofReal (f s.2.2)) := hℓ.mul (hf.ennreal_ofReal.comp (by fun_prop))
  rw [shiftedReadoutOn, ← staticSliceIntegral_lintegral σ p.toNonSignaling hA hJ hF]
  refine lintegral_congr fun y => ?_
  rw [retained_bin_operatorMoment_eq_static σ p y hW hT hf hf₀ hC hbound]
  exact (lintegral_const_mul _ hg).symm

private theorem windowTrackingOn_eq_static (σ : ℝ) (p : NonSignalingPolicy d)
    {A : Set (SenderMark d)} {J : Set (Signal d)} (hA : MeasurableSet A) (hJ : MeasurableSet J) :
    windowTrackingOn σ p A J =
      ∫⁻ s in staticEvent A J univ, noiseLikelihood (s.1.2 - s.2.1) * Testing.trackingLoss s
        ∂Comparison.staticLaw σ p := by
  let E := staticEvent A J (univ : Set (Signal d))
  let ℓ (s : Transcript d) := noiseLikelihood (s.1.2 - s.2.1)
  have hE : MeasurableSet E := measurableSet_staticEvent hA hJ MeasurableSet.univ
  have hℓ : Measurable ℓ := (noiseLikelihood_measurable d).comp (by fun_prop)
  change (∫⁻ s in E, Testing.trackingLoss s ∂actualLaw σ p) = _
  rw [← law_actual, law, restrict_withDensity hE]
  change (∫⁻ s, Testing.trackingLoss s ∂((Comparison.staticLaw σ p).restrict E).withDensity ℓ) = _
  rw [lintegral_withDensity_eq_lintegral_mul _ hℓ trackingLoss_measurable]
  rfl

private theorem shiftedBinError_eq_static (σ : ℝ) (p : FiniteQuantumPolicy d n)
    {W : Set (SenderMark d)} {T J : Set (Signal d)}
    (hW : MeasurableSet W) (hT : MeasurableSet T) (hJ : MeasurableSet J)
    (c : Signal d) (err : ℝ≥0∞) :
    (∫⁻ s in staticEvent (W ∩ Prod.fst ⁻¹' T) J univ, noiseLikelihood (s.1.2 - c) * err
      ∂Comparison.staticLaw σ p.toNonSignaling) =
      err * ENNReal.ofReal (retainedBinMass σ p.toFiniteQuantumMeasurements W T) *
        (∫⁻ y in J, noiseLikelihood (y - c)) := by
  let A := W ∩ Prod.fst ⁻¹' T
  have hA : MeasurableSet A := hW.inter (hT.preimage measurable_fst)
  have hℓ : Measurable (fun s : Transcript d => noiseLikelihood (s.1.2 - c)) :=
    (noiseLikelihood_measurable d).comp (by fun_prop)
  have hG : Measurable (fun s : Transcript d => noiseLikelihood (s.1.2 - c) * err) :=
    hℓ.mul measurable_const
  rw [← staticSliceIntegral_lintegral σ p.toNonSignaling hA hJ hG]
  calc
    _ = ∫⁻ y in J, noiseLikelihood (y - c) *
        (err * ENNReal.ofReal (retainedBinMass σ p.toFiniteQuantumMeasurements W T)) := by
      refine lintegral_congr fun y => ?_
      change (∫⁻ z in sliceEvent A univ, noiseLikelihood (y - c) * err
        ∂staticAt σ p.toNonSignaling y) = _
      rw [setLIntegral_const, retained_bin_static_mass σ p y hW hT, mul_assoc]
    _ = _ := by
      have hm : Measurable (fun y : Signal d => noiseLikelihood (y - c)) :=
        (noiseLikelihood_measurable d).comp (by fun_prop)
      rw [lintegral_mul_const _ hm, mul_comm]

private theorem shifted_charge_le {κ shift physical loss charge error : ℝ≥0∞}
    (hκ : κ ≤ 1) (hshift : κ * shift ≤ physical) (hcharge : charge ≤ loss + error) :
    κ * (shift * charge) ≤ physical * loss + shift * error := by
  rw [← mul_assoc]
  calc
    _ ≤ (κ * shift) * (loss + error) := mul_le_mul' le_rfl hcharge
    _ = (κ * shift) * loss + (κ * shift) * error := mul_add _ _ _
    _ ≤ _ := add_le_add (mul_le_mul' hshift le_rfl)
      (mul_le_mul' (by simpa only [one_mul] using mul_le_mul' hκ (le_refl shift)) le_rfl)

private theorem static_shifted_cost_le
    (ν : Measure (Transcript d)) {E : Set (Transcript d)} (hE : MeasurableSet E)
    (c : Signal d) (κ : ℝ≥0∞) (hκ : κ ≤ 1) (f : Signal d → ℝ) (hf : Measurable f)
    {err : ℝ} (herr : 0 ≤ err)
    (hlower : ∀ s ∈ E, κ * noiseLikelihood (s.1.2 - c) ≤ noiseLikelihood (s.1.2 - s.2.1))
    (hread : ∀ s ∈ E, f s.2.2 ≤ ‖s.2.1 - s.2.2‖ ^ 2 + err) :
    κ * (∫⁻ s in E, noiseLikelihood (s.1.2 - c) * ENNReal.ofReal (f s.2.2) ∂ν) ≤
      (∫⁻ s in E, noiseLikelihood (s.1.2 - s.2.1) * Testing.trackingLoss s ∂ν) +
      (∫⁻ s in E, noiseLikelihood (s.1.2 - c) * ENNReal.ofReal err ∂ν) := by
  let ℓ (s : Transcript d) := noiseLikelihood (s.1.2 - s.2.1)
  let ℓc (s : Transcript d) := noiseLikelihood (s.1.2 - c)
  let F (s : Transcript d) := ℓc s * ENNReal.ofReal (f s.2.2)
  let K (s : Transcript d) := ℓ s * Testing.trackingLoss s
  let G (s : Transcript d) := ℓc s * ENNReal.ofReal err
  have hℓ : Measurable ℓ := (noiseLikelihood_measurable d).comp (by fun_prop)
  have hℓc : Measurable ℓc := (noiseLikelihood_measurable d).comp (by fun_prop)
  have hF : Measurable F := hℓc.mul (hf.ennreal_ofReal.comp (by fun_prop))
  have hK : Measurable K := hℓ.mul trackingLoss_measurable
  change κ * (∫⁻ s in E, F s ∂ν) ≤ (∫⁻ s in E, K s ∂ν) + (∫⁻ s in E, G s ∂ν)
  calc
    _ = ∫⁻ s in E, κ * F s ∂ν := (lintegral_const_mul _ hF).symm
    _ ≤ ∫⁻ s in E, K s + G s ∂ν := by
      apply setLIntegral_mono' hE
      intro s hs
      have hread' : ENNReal.ofReal (f s.2.2) ≤ Testing.trackingLoss s + ENNReal.ofReal err := by
        rw [Testing.trackingLoss, ← ENNReal.ofReal_add (sq_nonneg _) herr]
        exact ENNReal.ofReal_le_ofReal (hread s hs)
      exact shifted_charge_le hκ (hlower s hs) hread'
    _ = _ := lintegral_add_left hK G

private theorem static_shifted_geometry_le (ν : Measure (Transcript d))
    {A : Set (SenderMark d)} {J : Set (Signal d)}
    (hA : MeasurableSet A) (hJ : MeasurableSet J)
    {c : Signal d} {L b : ℝ} (hL : 0 ≤ L) (hb : 0 ≤ b)
    (hu : ∀ m ∈ A, ‖m.2 - c‖ ≤ b) (hy : ∀ y ∈ J, ‖y - c‖ ≤ L)
    (f : Signal d → ℝ) (hf : Measurable f) {err : ℝ} (herr : 0 ≤ err)
    (hread : ∀ m ∈ A, ∀ v, f v ≤ ‖m.2 - v‖ ^ 2 + err) :
    let E := staticEvent A J (univ : Set (Signal d))
    ENNReal.ofReal (likelihoodFactor L b) *
      (∫⁻ s in E, noiseLikelihood (s.1.2 - c) * ENNReal.ofReal (f s.2.2) ∂ν) ≤
      (∫⁻ s in E, noiseLikelihood (s.1.2 - s.2.1) * Testing.trackingLoss s ∂ν) +
      (∫⁻ s in E, noiseLikelihood (s.1.2 - c) * ENNReal.ofReal err ∂ν) := by
  let E := staticEvent A J (univ : Set (Signal d))
  let κ := ENNReal.ofReal (likelihoodFactor L b)
  have hE : MeasurableSet E := measurableSet_staticEvent hA hJ MeasurableSet.univ
  have hκ : κ ≤ 1 := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (likelihoodFactor_le_one hL hb)
  have hlower (s : Transcript d) (hs : s ∈ E) :
      κ * noiseLikelihood (s.1.2 - c) ≤ noiseLikelihood (s.1.2 - s.2.1) :=
    likelihood_shift_lower (c := c) (u := s.2.1) (y := s.1.2)
      (hy s.1.2 hs.1) (hu (senderMark s) hs.2.1)
  have hr (s : Transcript d) (hs : s ∈ E) : f s.2.2 ≤ ‖s.2.1 - s.2.2‖ ^ 2 + err :=
    hread (senderMark s) hs.2.1 s.2.2
  exact static_shifted_cost_le ν hE c κ hκ f hf herr hlower hr

private theorem transport_shifted_bound {k M R C E F U : ℝ≥0∞}
    (hM : M = U) (hR : R = C) (hE : E = F)
    (h : k * U ≤ C + E) : k * M ≤ R + F := by
  rw [hM, hR, ← hE]
  exact h

/-- A bounded scalar readout with an additive error is paid by physical
window tracking and an error proportional to the current retained bin. -/
theorem shifted_readout_le_windowTrackingOn (σ : ℝ) (p : FiniteQuantumPolicy d n)
    {W : Set (SenderMark d)} {T J : Set (Signal d)}
    (hW : MeasurableSet W) (hT : MeasurableSet T) (hJ : MeasurableSet J)
    {c : Signal d} {L b : ℝ} (hL : 0 ≤ L) (hb : 0 ≤ b)
    (hu : ∀ m ∈ W ∩ Prod.fst ⁻¹' T, ‖m.2 - c‖ ≤ b)
    (hy : ∀ y ∈ J, ‖y - c‖ ≤ L)
    {f : Signal d → ℝ} (hf : Measurable f) (hf₀ : ∀ v, 0 ≤ f v)
    {C err : ℝ} (hC : 0 ≤ C) (hbound : ∀ v, f v ≤ C) (herr : 0 ≤ err)
    (hread : ∀ m ∈ W ∩ Prod.fst ⁻¹' T, ∀ v, f v ≤ ‖m.2 - v‖ ^ 2 + err) :
    ENNReal.ofReal (likelihoodFactor L b) * shiftedReadoutOn σ p W T J c f ≤
      windowTrackingOn σ p.toNonSignaling (W ∩ Prod.fst ⁻¹' T) J +
        ENNReal.ofReal err * ENNReal.ofReal (retainedBinMass σ p.toFiniteQuantumMeasurements W T) *
          (∫⁻ y in J, noiseLikelihood (y - c)) := by
  have hA : MeasurableSet (W ∩ Prod.fst ⁻¹' T) := hW.inter (hT.preimage measurable_fst)
  have h := static_shifted_geometry_le (Comparison.staticLaw σ p.toNonSignaling)
    hA hJ hL hb hu hy f hf herr hread
  exact transport_shifted_bound
    (shiftedReadoutOn_eq_static σ p hW hT hJ c hf hf₀ hC hbound)
    (windowTrackingOn_eq_static σ p.toNonSignaling hA hJ)
    (shiftedBinError_eq_static σ p hW hT hJ c (ENNReal.ofReal err)) h

/-- The longitudinal squared readout of the receiver action clipped radially
about zero. -/
def radialReadout (B H : ℝ) (e v : Signal d) : ℝ :=
  (⟪e, receiverClip B 0 v⟫ - H) ^ 2

private theorem receiver_section_meas
    (f : Signal d × Signal d → Signal d) (hf : Measurable f) (y : Signal d) :
    Measurable (fun v => f (y, v)) :=
  hf.comp (measurable_prodMk_left (x := y))

private theorem measurable_receiverClip_at (B : ℝ) (y : Signal d) :
    Measurable (receiverClip B y) :=
  receiver_section_meas (fun z => receiverClip B z.1 z.2) (measurable_receiverClip B) y

@[fun_prop] theorem radialReadout_measurable (B H : ℝ) (e : Signal d) :
    Measurable (radialReadout B H e) := by
  have hclip : Measurable (receiverClip B (0 : Signal d)) :=
    measurable_receiverClip_at B 0
  unfold radialReadout
  fun_prop

private theorem radial_abs_le (B H : ℝ) {e : Signal d} (he : ‖e‖ = 1) (hH : 0 ≤ H)
    (hB : H ≤ B) (v : Signal d) : |⟪e, receiverClip B 0 v⟫ - H| ≤ B + H := by
  have hv : ‖receiverClip B 0 v‖ ≤ B := by
    simpa only [sub_zero] using receiverClip_norm_offset_le (hH.trans hB) 0 v
  have hi : |⟪e, receiverClip B 0 v⟫| ≤ ‖receiverClip B 0 v‖ := by
    simpa only [he, one_mul] using abs_real_inner_le_norm e (receiverClip B 0 v)
  exact (abs_sub _ _).trans (add_le_add (hi.trans hv) (by rw [abs_of_nonneg hH]))

theorem radialReadout_le_bound {B H : ℝ} {e : Signal d} (he : ‖e‖ = 1)
    (hH : 0 ≤ H) (hB : H ≤ B) (v : Signal d) :
    radialReadout B H e v ≤ (B + H) ^ 2 :=
  (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) (radial_abs_le B H he hH hB v) 2)

/-- One-sided tracking comparison for the same radial clipping used in the central cost. -/
theorem radialReadout_le_tracking (B H : ℝ) {e : Signal d} (he : ‖e‖ = 1)
    (hH : 0 ≤ H) (hB : H ≤ B) {u : Signal d} (v : Signal d) {b : ℝ}
    (hb : 0 ≤ b) (hu : ‖u - H • e‖ ≤ b) :
    radialReadout B H e v ≤ ‖u - v‖ ^ 2 + 2 * (B + H) * b := by
  let a := |⟪e, receiverClip B 0 v⟫ - H|
  let k := ‖u - v‖
  have ha : 0 ≤ a := abs_nonneg _
  have hk : 0 ≤ k := norm_nonneg _
  have haB : a ≤ B + H := radial_abs_le B H he hH hB v
  have hc : ‖H • e‖ = H := by rw [norm_smul, Real.norm_of_nonneg hH, he, mul_one]
  have hi : ⟪e, H • e⟫ = H := by
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq, he, one_pow, mul_one]
  have hp : ‖H • e - receiverClip B 0 v‖ ≤ ‖H • e - v‖ :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      (receiverClip_error_sq_le_of_inside (hH.trans hB) (H • e) 0 v (by simpa only [sub_zero, hc] using hB))
  have hka : a ≤ k + b := by
    calc
      a = |⟪e, receiverClip B 0 v - H • e⟫| := by rw [inner_sub_right, hi]
      _ ≤ ‖receiverClip B 0 v - H • e‖ := by
        simpa only [he, one_mul] using abs_real_inner_le_norm e (receiverClip B 0 v - H • e)
      _ = ‖H • e - receiverClip B 0 v‖ := norm_sub_rev _ _
      _ ≤ ‖H • e - v‖ := hp
      _ ≤ ‖H • e - u‖ + ‖u - v‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ b + k := by rw [norm_sub_rev (H • e) u]; exact add_le_add_left hu _
      _ = k + b := add_comm _ _
  have hBH : 0 ≤ B + H := add_nonneg (hH.trans hB) hH
  have hsq : a ^ 2 = radialReadout B H e v := sq_abs _
  rw [← hsq]
  change a ^ 2 ≤ k ^ 2 + 2 * (B + H) * b
  by_cases h : k ≤ a
  · have hmul := mul_le_mul (show a - k ≤ b by linarith only [hka])
      (show a + k ≤ 2 * (B + H) by linarith only [haB, h]) (add_nonneg ha hk) hb
    nlinarith only [hmul]
  · exact (pow_le_pow_left₀ ha (le_of_not_ge h) 2).trans
      (le_add_of_nonneg_right (mul_nonneg (mul_nonneg (by norm_num) hBH) hb))

/-- The Gaussian window lower bound for the clipped longitudinal operator
moment of one retained bin. The additive error is proportional to that
bin's weighted trace and its shifted Gaussian window mass. -/
theorem radial_readout_le_windowTrackingOn (σ : ℝ) (p : FiniteQuantumPolicy d n)
    {W : Set (SenderMark d)} {T J : Set (Signal d)}
    (hW : MeasurableSet W) (hT : MeasurableSet T) (hJ : MeasurableSet J)
    {e : Signal d} (he : ‖e‖ = 1) {B H L b : ℝ}
    (hH : 0 ≤ H) (hB : H ≤ B) (hL : 0 ≤ L) (hb : 0 ≤ b)
    (hu : ∀ m ∈ W ∩ Prod.fst ⁻¹' T, ‖m.2 - H • e‖ ≤ b)
    (hy : ∀ y ∈ J, ‖y - H • e‖ ≤ L) :
    ENNReal.ofReal (likelihoodFactor L b) *
        shiftedReadoutOn σ p W T J (H • e) (radialReadout B H e) ≤
      windowTrackingOn σ p.toNonSignaling (W ∩ Prod.fst ⁻¹' T) J +
        ENNReal.ofReal (2 * (B + H) * b) *
          ENNReal.ofReal (retainedBinMass σ p.toFiniteQuantumMeasurements W T) *
          (∫⁻ y in J, noiseLikelihood (y - H • e)) := by
  refine shifted_readout_le_windowTrackingOn σ p hW hT hJ hL hb hu hy
    (radialReadout_measurable B H e) (fun _ => sq_nonneg _)
    (C := (B + H) ^ 2) (sq_nonneg _) ?_ ?_ ?_
  · exact radialReadout_le_bound he hH hB
  · exact mul_nonneg (mul_nonneg (by norm_num) (add_nonneg (hH.trans hB) hH)) hb
  · exact fun m hm v => radialReadout_le_tracking B H he hH hB v hb (hu m hm)

end

end Journal.RareReadout
