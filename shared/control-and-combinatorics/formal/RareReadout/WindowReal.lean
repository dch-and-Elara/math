import RareReadout.Window
import Coarse.Discarded
import Mathlib.MeasureTheory.Measure.GiryMonad

namespace Journal.RareReadout

open Gaussian Comparison Testing QuantumTest Journal.Localization Journal.KernelBound Journal.Window
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal RealInnerProductSpace ComplexOrder

noncomputable section

variable {d n : ℕ}

set_option maxHeartbeats 250000

/-- The real shifted Gaussian density times the unnormalized bin moment. -/
def shiftedReadoutIntegrand (σ : ℝ) (p : FiniteQuantumPolicy d n)
    (W : Set (SenderMark d)) (T : Set (Signal d)) (c : Signal d)
    (f : Signal d → ℝ) (y : Signal d) : ℝ :=
  (noiseLikelihood (y - c)).toReal * ((sourceLaw d σ).real T *
    tracePair (retainedConditionalBin p.toFiniteQuantumMeasurements (sourceLaw d σ) W T)
      (operatorMoment (p.bob.outcome y) f))

private theorem binMoment_nonneg (σ : ℝ) (p : FiniteQuantumPolicy d n)
    (y : Signal d) {W : Set (SenderMark d)} (hW : MeasurableSet W) (T : Set (Signal d))
    {f : Signal d → ℝ} (hf : Measurable f) (hf₀ : ∀ v, 0 ≤ f v)
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ v, f v ≤ C) :
    0 ≤ (sourceLaw d σ).real T *
      tracePair (retainedConditionalBin p.toFiniteQuantumMeasurements (sourceLaw d σ) W T)
        (operatorMoment (p.bob.outcome y) f) := by
  rw [retainedConditionalBin_weighted_trace p.toFiniteQuantumMeasurements _ hW]
  apply integral_nonneg
  intro x
  have hx := receiver_cell_moment_actual p x y (measurable_prodMk_left (x := x) hW) f hf hC
    (fun v => by rw [abs_of_nonneg (hf₀ v)]; exact hbound v)
  change 0 ≤ tracePair (p.alice.outcome x (Prod.mk x ⁻¹' W))
    (operatorMoment (p.bob.outcome y) f)
  rw [hx]
  exact integral_nonneg hf₀

theorem retainedBinMass_nonneg (σ : ℝ) (p : FiniteQuantumMeasurements d n)
    {W : Set (SenderMark d)} (hW : MeasurableSet W) (T : Set (Signal d)) :
    0 ≤ retainedBinMass σ p W T := by
  have hμ : 0 ≤ (sourceLaw d σ).real T := measureReal_nonneg
  have hA : (retainedConditionalBin p (sourceLaw d σ) W T).PosSemidef :=
    (retained_bin_posSemidef p (sourceLaw d σ) hW T).smul (inv_nonneg.mpr hμ)
  have ht := tracePair_nonneg hA (Matrix.PosSemidef.one (n := Fin n) (R := ℂ))
  exact mul_nonneg hμ (by simpa only [tracePair, mul_one] using ht)

private theorem staticSlice_readout_measurable (σ : ℝ) (p : NonSignalingPolicy d)
    {A : Set (SenderMark d)} (hA : MeasurableSet A)
    {g : Signal d × (Signal d × Signal d) → ℝ≥0∞} (hg : Measurable g) :
    Measurable (fun y => staticSliceIntegral σ p A y g) := by
  let E := sliceEvent A (univ : Set (Signal d))
  have hE : MeasurableSet E := measurableSet_sliceEvent hA MeasurableSet.univ
  have hm : Measurable (staticAt σ p) :=
    Measure.measurable_of_measurable_coe _ fun _ hs => measurable_staticAt_apply σ p hs
  have heq : (fun y => staticSliceIntegral σ p A y g) =
      fun y => ∫⁻ z, E.indicator g z ∂staticAt σ p y :=
    funext fun y => (lintegral_indicator (μ := staticAt σ p y) hE g).symm
  rw [heq]
  exact (Measure.measurable_lintegral (hg.indicator hE)).comp hm

private theorem shifted_noise_lintegral (c : Signal d) :
    (∫⁻ y, noiseLikelihood (y - c)) = 1 := by
  calc
    _ = ∫⁻ y : Signal d, noiseLikelihood y := lintegral_sub_right_eq_self (μ := volume) _ c
    _ = 1 := noiseLikelihood_integrates_to_one d

private theorem shifted_noise_integrable (c : Signal d) :
    Integrable (fun y => (noiseLikelihood (y - c)).toReal) := by
  have hm : Measurable (fun y => noiseLikelihood (y - c)) :=
    (noiseLikelihood_measurable d).comp (by fun_prop)
  apply integrable_toReal_of_lintegral_ne_top hm.aemeasurable
  rw [shifted_noise_lintegral]
  exact ENNReal.one_ne_top

private theorem shiftedReadoutIntegrand_integrable (σ : ℝ) (p : FiniteQuantumPolicy d n)
    {W : Set (SenderMark d)} {T : Set (Signal d)} (hW : MeasurableSet W) (hT : MeasurableSet T)
    (c : Signal d) {f : Signal d → ℝ} (hf : Measurable f) (hf₀ : ∀ v, 0 ≤ f v)
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ v, f v ≤ C) :
    Integrable (shiftedReadoutIntegrand σ p W T c f) := by
  let A := W ∩ Prod.fst ⁻¹' T
  let F (z : Signal d × (Signal d × Signal d)) := ENNReal.ofReal (f z.2.2)
  let g (y : Signal d) := noiseLikelihood (y - c) * staticSliceIntegral σ p.toNonSignaling A y F
  have hA : MeasurableSet A := hW.inter (hT.preimage measurable_fst)
  have hF : Measurable F := hf.ennreal_ofReal.comp (by fun_prop)
  have hℓ : Measurable (fun y => noiseLikelihood (y - c)) :=
    (noiseLikelihood_measurable d).comp (by fun_prop)
  have hg : Measurable g := hℓ.mul (staticSlice_readout_measurable σ p.toNonSignaling hA hF)
  have hupper : (∫⁻ y, g y) ≤ ENNReal.ofReal C := by
    calc
      _ ≤ ∫⁻ y, noiseLikelihood (y - c) * ENNReal.ofReal C := by
        apply lintegral_mono
        intro y
        apply mul_le_mul' le_rfl
        unfold staticSliceIntegral
        calc
          _ ≤ ∫⁻ z in sliceEvent A univ, ENNReal.ofReal C ∂staticAt σ p.toNonSignaling y :=
            lintegral_mono fun z => ENNReal.ofReal_le_ofReal (hbound z.2.2)
          _ = ENNReal.ofReal C * staticAt σ p.toNonSignaling y (sliceEvent A univ) :=
            setLIntegral_const _ _
          _ ≤ ENNReal.ofReal C := by
            simpa only [mul_one] using
              mul_le_mul' (le_refl (ENNReal.ofReal C)) (prob_le_one (μ := staticAt σ p.toNonSignaling y) (s := sliceEvent A univ))
      _ = _ := by rw [lintegral_mul_const _ hℓ, shifted_noise_lintegral, one_mul]
  have hi := integrable_toReal_of_lintegral_ne_top hg.aemeasurable
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hupper)
  have heq : (fun y => (g y).toReal) = shiftedReadoutIntegrand σ p W T c f := by
    funext y
    change (noiseLikelihood (y - c) * staticSliceIntegral σ p.toNonSignaling A y F).toReal = _
    rw [← retained_bin_operatorMoment_eq_static σ p y hW hT hf hf₀ hC hbound,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (binMoment_nonneg σ p y hW T hf hf₀ hC hbound)]
    rfl
  rwa [heq] at hi

/-- The real radial moment integrand is integrable on every observation window. -/
theorem radial_shiftedReadout_integrableOn (σ : ℝ) (p : FiniteQuantumPolicy d n)
    {W : Set (SenderMark d)} {T : Set (Signal d)} (hW : MeasurableSet W) (hT : MeasurableSet T)
    (J : Set (Signal d)) {B H : ℝ} {e : Signal d} (he : ‖e‖ = 1)
    (hH : 0 ≤ H) (hB : H ≤ B) :
    IntegrableOn (shiftedReadoutIntegrand σ p W T (H • e) (radialReadout B H e)) J :=
  (shiftedReadoutIntegrand_integrable σ p hW hT (H • e) (radialReadout_measurable B H e)
    (fun _ => sq_nonneg _) (sq_nonneg _) (radialReadout_le_bound he hH hB)).restrict

/-- The real radial moment is nonnegative at each observation. -/
theorem radial_shiftedReadout_nonneg (σ : ℝ) (p : FiniteQuantumPolicy d n)
    {W : Set (SenderMark d)} {T : Set (Signal d)} (hW : MeasurableSet W)
    {B H : ℝ} {e : Signal d} (he : ‖e‖ = 1) (hH : 0 ≤ H) (hB : H ≤ B)
    (y : Signal d) :
    0 ≤ shiftedReadoutIntegrand σ p W T (H • e) (radialReadout B H e) y :=
  mul_nonneg ENNReal.toReal_nonneg
    (binMoment_nonneg σ p y hW T (radialReadout_measurable B H e)
      (fun _ => sq_nonneg _) (sq_nonneg _) (radialReadout_le_bound he hH hB))

theorem radial_shiftedReadout_integral_nonneg (σ : ℝ) (p : FiniteQuantumPolicy d n)
    {W : Set (SenderMark d)} {T : Set (Signal d)} (hW : MeasurableSet W)
    (J : Set (Signal d)) {B H : ℝ} {e : Signal d} (he : ‖e‖ = 1)
    (hH : 0 ≤ H) (hB : H ≤ B) :
    0 ≤ ∫ y in J, shiftedReadoutIntegrand σ p W T (H • e) (radialReadout B H e) y :=
  integral_nonneg (radial_shiftedReadout_nonneg σ p (T := T) hW he hH hB)

theorem actual_tracking_integrableOn (σ : ℝ) (p : NonSignalingPolicy d)
    (hm : FiniteActionMoments σ p) (A : Set (Transcript d)) :
    IntegrableOn (fun s => ‖s.2.1 - s.2.2‖ ^ 2) A (actualLaw σ p) :=
  (((Coarse.actual_memLp_outputs σ p hm).1.sub
    (Coarse.actual_memLp_outputs σ p hm).2).integrable_norm_pow (by decide : 2 ≠ 0)).restrict

/-- Real-valued window lower bound, charged to the entire physical tracking
of the same retained bin. Both real integrals are finite and the error
uses the bin's own weighted trace. -/
theorem radial_readout_le_windowTrackingOn_real (σ : ℝ) (p : FiniteQuantumPolicy d n)
    (hm : FiniteActionMoments σ p.toNonSignaling)
    {W : Set (SenderMark d)} {T J : Set (Signal d)}
    (hW : MeasurableSet W) (hT : MeasurableSet T) (hJ : MeasurableSet J)
    {e : Signal d} (he : ‖e‖ = 1) {B H L b : ℝ}
    (hH : 0 ≤ H) (hB : H ≤ B) (hL : 0 ≤ L) (hb : 0 ≤ b)
    (hu : ∀ m ∈ W ∩ Prod.fst ⁻¹' T, ‖m.2 - H • e‖ ≤ b)
    (hy : ∀ y ∈ J, ‖y - H • e‖ ≤ L) :
    likelihoodFactor L b *
        (∫ y in J, shiftedReadoutIntegrand σ p W T (H • e) (radialReadout B H e) y) ≤
      (∫ s in senderMark ⁻¹' (W ∩ Prod.fst ⁻¹' T), ‖s.2.1 - s.2.2‖ ^ 2
        ∂actualLaw σ p.toNonSignaling) +
      2 * (B + H) * b * retainedBinMass σ p.toFiniteQuantumMeasurements W T *
        (∫ y in J, (noiseLikelihood (y - H • e)).toReal) := by
  let A := W ∩ Prod.fst ⁻¹' T
  let μ := actualLaw σ p.toNonSignaling
  let f := radialReadout B H e
  let c : Signal d := H • e
  let Q := ∫ y in J, shiftedReadoutIntegrand σ p W T c f y
  let K := ∫ s in senderMark ⁻¹' A, ‖s.2.1 - s.2.2‖ ^ 2 ∂μ
  let N := ∫ y in J, (noiseLikelihood (y - c)).toReal
  let M := retainedBinMass σ p.toFiniteQuantumMeasurements W T
  let E := 2 * (B + H) * b
  have hden (y : Signal d) : noiseLikelihood (y - c) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hn (y : Signal d) : 0 ≤ shiftedReadoutIntegrand σ p W T c f y :=
    radial_shiftedReadout_nonneg σ p hW he hH hB y
  have hQ : shiftedReadoutOn σ p W T J c f = ENNReal.ofReal Q := by
    unfold Q
    rw [ofReal_integral_eq_lintegral_ofReal
      (radial_shiftedReadout_integrableOn σ p hW hT J he hH hB) (ae_of_all _ hn)]
    unfold shiftedReadoutOn
    refine lintegral_congr fun y => ?_
    rw [shiftedReadoutIntegrand, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (hden y)]
  have hN : (∫⁻ y in J, noiseLikelihood (y - c)) = ENNReal.ofReal N := by
    unfold N
    rw [ofReal_integral_eq_lintegral_ofReal (shifted_noise_integrable c).restrict
      (ae_of_all _ fun _ => ENNReal.toReal_nonneg)]
    exact lintegral_congr fun y => (ENNReal.ofReal_toReal (hden y)).symm
  have hK : windowTrackingOn σ p.toNonSignaling A J ≤ ENNReal.ofReal K := by
    unfold K
    rw [ofReal_integral_eq_lintegral_ofReal
      (actual_tracking_integrableOn σ p.toNonSignaling hm (senderMark ⁻¹' A))
      (ae_of_all _ fun _ => sq_nonneg _)]
    exact lintegral_mono_set (fun _ hs => hs.2.1)
  have h := (radial_readout_le_windowTrackingOn σ p hW hT hJ he hH hB hL hb hu hy).trans
    (add_le_add hK (le_refl (ENNReal.ofReal E * ENNReal.ofReal M *
      (∫⁻ y in J, noiseLikelihood (y - c)))))
  change ENNReal.ofReal (likelihoodFactor L b) * shiftedReadoutOn σ p W T J c f ≤
    ENNReal.ofReal K + ENNReal.ofReal E * ENNReal.ofReal M *
      (∫⁻ y in J, noiseLikelihood (y - c)) at h
  rw [hQ, hN] at h
  have hK₀ : 0 ≤ K := integral_nonneg fun _ => sq_nonneg _
  have hN₀ : 0 ≤ N := integral_nonneg fun _ => ENNReal.toReal_nonneg
  have hM₀ : 0 ≤ M := retainedBinMass_nonneg σ p.toFiniteQuantumMeasurements hW T
  have hE₀ : 0 ≤ E := mul_nonneg (mul_nonneg (by norm_num) (add_nonneg (hH.trans hB) hH)) hb
  have hnonneg : 0 ≤ K + E * M * N :=
    add_nonneg hK₀ (mul_nonneg (mul_nonneg hE₀ hM₀) hN₀)
  apply (ENNReal.ofReal_le_ofReal_iff hnonneg).mp
  rw [ENNReal.ofReal_mul (likelihoodFactor_pos L b).le,
    ENNReal.ofReal_add hK₀ (mul_nonneg (mul_nonneg hE₀ hM₀) hN₀),
    ENNReal.ofReal_mul (mul_nonneg hE₀ hM₀), ENNReal.ofReal_mul hE₀]
  exact h

end

end Journal.RareReadout
