import Annulus.Reference
import Localization.Bounds
import Window.Geometry

namespace Journal.Annulus

open Journal.Gaussian Journal.Comparison Journal.Localization Journal.Window MeasureTheory Set
open scoped ENNReal InnerProductSpace

variable {d : ℕ}

private theorem shifted_on_smallSender (a h z : ℝ) {m : SenderMark d} (hm : m ∈ smallSender a h z) :
    ‖shiftedAction a (clippedShift a h) m‖ ≤ 2 * z := by
  have hδ : clippedShift a h m = senderDisplacement a m := ite_eq_left hm.1
  unfold shiftedAction
  rw [hδ]
  exact (norm_add_le _ _).trans (by linarith only [hm.2.1, hm.2.2])

set_option maxHeartbeats 650000 in
private theorem good_tracking_compare (σ a β h z r : ℝ) (p : NonSignalingPolicy d)
    {W : Set (Signal d)} (hW : MeasurableSet W) (hr : ∀ y ∈ W, ‖y‖ ≤ r) :
    let E := senderMark ⁻¹' smallSender a h z ∩ observationWindow W
    ENNReal.ofReal (likelihoodFactor r (2 * z)) *
      (∫⁻ s in E, ENNReal.ofReal (‖centeredOffset β (clippedShift a h) s‖ ^ 2) ∂zeroLaw σ p) ≤
      retainedTracking σ a β h p := by
  let E := senderMark ⁻¹' smallSender a h z ∩ observationWindow W
  let c := shiftedAction a (clippedShift (d := d) a h)
  let f : Transcript d → ℝ≥0∞ := fun s => ENNReal.ofReal (‖centeredOffset β (clippedShift a h) s‖ ^ 2)
  let ρ : Transcript d → ℝ≥0∞ := fun s => noiseLikelihood s.1.2
  let w : Transcript d → ℝ≥0∞ := fun s => noiseLikelihood (noise c s)
  have hE : MeasurableSet E := ((measurableSet_smallSender a h z).preimage measurable_senderMark).inter
    (measurableSet_observationWindow hW)
  have hf : Measurable f := by unfold f; fun_prop
  have hρ : Measurable ρ := (noiseLikelihood_measurable d).comp (by fun_prop)
  have hw : Measurable w := (noiseLikelihood_measurable d).comp
    (measurable_noise (measurable_shiftedAction a (measurable_clippedShift a h)))
  have hzero : zeroLaw σ p = (staticLaw σ p).withDensity ρ := by
    unfold zeroLaw law
    simp only [noise, affineAction, zero_smul, sub_zero, ρ]
  have hc : law σ p c = (staticLaw σ p).withDensity w := rfl
  change ENNReal.ofReal (likelihoodFactor r (2 * z)) * (∫⁻ s in E, f s ∂zeroLaw σ p) ≤ _
  rw [hzero, restrict_withDensity hE, lintegral_withDensity_eq_lintegral_mul _ hρ hf]
  have hmul : Measurable (fun s => ρ s * f s) := hρ.mul hf
  change ENNReal.ofReal (likelihoodFactor r (2 * z)) * (∫⁻ s in E, ρ s * f s ∂staticLaw σ p) ≤ _
  rw [← lintegral_const_mul _ hmul]
  calc
    _ ≤ ∫⁻ s in E, w s * f s ∂staticLaw σ p := by
      refine setLIntegral_mono (hw.mul hf) fun s hs => ?_
      have hy : ‖s.1.2 - (0 : Signal d)‖ ≤ r := by simpa only [sub_zero] using hr _ hs.2
      have hu : ‖c (senderMark s) - (0 : Signal d)‖ ≤ 2 * z := by
        simpa only [sub_zero] using shifted_on_smallSender a h z hs.1
      have hl : ENNReal.ofReal (likelihoodFactor r (2 * z)) * ρ s ≤ w s := by
        simpa only [sub_zero, ρ, w, noise] using likelihood_shift_lower hy hu
      rw [← mul_assoc]
      exact mul_le_mul' hl le_rfl
    _ = ∫⁻ s in E, f s ∂law σ p c := by
      rw [hc, restrict_withDensity hE, lintegral_withDensity_eq_lintegral_mul _ hw hf]
      rfl
    _ ≤ _ := lintegral_mono_set (fun _ hs => hs.1.1)

private theorem norm_add_sq_le_young {lam : ℝ} (hlam : 0 < lam) (x y : Signal d) :
    ‖x + y‖ ^ 2 ≤ (1 + lam) * ‖x‖ ^ 2 + (1 + lam⁻¹) * ‖y‖ ^ 2 := by
  rw [norm_add_sq_real]
  linarith only [young_inner hlam x y]

private theorem receiver_young (a β h lam r : ℝ) (hlam : 0 < lam) (hb : 0 ≤ β) (hb' : β ≤ 1)
    (s : Transcript d) (hy : ‖s.1.2‖ ≤ r) :
    ‖s.2.2‖ ^ 2 ≤ (1 + lam) * ‖centeredOffset β (clippedShift a h) s‖ ^ 2 +
      (2 * (1 + lam⁻¹)) * (‖clippedShift a h (senderMark s)‖ ^ 2 + β ^ 2 * r ^ 2) := by
  let δ := clippedShift a h (senderMark s)
  let U := (1 - β) • δ
  let V := β • s.1.2
  let S := centeredOffset β (clippedShift a h) s
  have hsum : s.2.2 = S + (U + V) := by
    unfold S U V δ centeredOffset receiverOffset
    abel
  have hU : ‖U‖ ≤ ‖δ‖ := by
    dsimp only [U]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hb')]
    exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
  have hV : ‖V‖ ≤ β * r := by
    dsimp only [V]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hb]
    exact mul_le_mul_of_nonneg_left hy hb
  have hUV : ‖U + V‖ ^ 2 ≤ 2 * (‖δ‖ ^ 2 + β ^ 2 * r ^ 2) := by
    have hn := pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le U V).trans (add_le_add hU hV)) 2
    exact hn.trans (by nlinarith [sq_nonneg (‖δ‖ - β * r)])
  rw [hsum]
  exact (norm_add_sq_le_young hlam S (U + V)).trans (by
    have h := mul_le_mul_of_nonneg_left hUV (show 0 ≤ 1 + lam⁻¹ by positivity)
    linarith only [h])

set_option maxHeartbeats 1200000 in
/-- Finite annulus step before bounding the exceptional sender mass. The
same estimate holds for any measurable observation window of radius `r`. -/
theorem centralReceiverSquare_le_tracking (σ a β h z B r lam : ℝ) (p : NonSignalingPolicy d)
    (hz : 0 ≤ z) (hlam : 0 < lam) (hb : 0 ≤ β) (hb' : β ≤ 1)
    (hcap : ∀ᵐ s ∂staticLaw σ p, ‖s.2.2 - s.1.2‖ ≤ B)
    {W : Set (Signal d)} (hW : MeasurableSet W) (hr₀ : 0 ≤ r) (hr : ∀ y ∈ W, ‖y‖ ≤ r) :
    ENNReal.ofReal (likelihoodFactor r (2 * z)) * centralReceiverSquare p W ≤
      ENNReal.ofReal (1 + lam) * retainedTracking σ a β h p +
      sourceLaw d 1 W *
        (ENNReal.ofReal ((B + r) ^ 2) * senderLaw σ p (smallSender a h z)ᶜ +
          ENNReal.ofReal (2 * (1 + lam⁻¹)) * (senderEnergy σ a h p + ENNReal.ofReal (β ^ 2 * r ^ 2))) := by
  let G := smallSender (d := d) a h z
  let D := senderMark ⁻¹' G
  let E := observationWindow W
  let μ := (zeroLaw σ p).restrict E
  let f : Transcript d → ℝ≥0∞ := fun s => ENNReal.ofReal (‖s.2.2‖ ^ 2)
  let fs : Transcript d → ℝ≥0∞ := fun s => ENNReal.ofReal (‖centeredOffset β (clippedShift a h) s‖ ^ 2)
  let fd : Transcript d → ℝ≥0∞ := fun s => ENNReal.ofReal (‖clippedShift a h (senderMark s)‖ ^ 2)
  let J := ENNReal.ofReal (likelihoodFactor r (2 * z))
  let L := ENNReal.ofReal (1 + lam)
  let C := ENNReal.ofReal (2 * (1 + lam⁻¹))
  let b := ENNReal.ofReal (β ^ 2 * r ^ 2)
  let mass := sourceLaw d 1 W
  let err := mass * (ENNReal.ofReal ((B + r) ^ 2) * senderLaw σ p Gᶜ + C * (senderEnergy σ a h p + b))
  have hG : MeasurableSet G := measurableSet_smallSender a h z
  have hD : MeasurableSet D := measurable_senderMark hG
  have hE : MeasurableSet E := measurableSet_observationWindow hW
  have hEae : ∀ᵐ s ∂μ, s.1.2 ∈ W := ae_restrict_mem hE
  have hfs : Measurable fs := by unfold fs; fun_prop
  have hfd : Measurable fd := by unfold fd; fun_prop
  have hzcap : ∀ᵐ s ∂μ, ‖s.2.2 - s.1.2‖ ≤ B :=
    ae_restrict_of_ae ((show zeroLaw σ p ≪ staticLaw σ p from withDensity_absolutelyContinuous _ _).ae_le hcap)
  have hMass : μ Dᶜ = senderLaw σ p Gᶜ * mass := by
    let g : Transcript d → SenderMark d × Signal d := fun s => (senderMark s, s.1.2)
    have hg : Measurable g := measurable_senderMark.prodMk (by fun_prop)
    have he : Dᶜ = g ⁻¹' (Gᶜ ×ˢ (univ : Set (Signal d))) := by ext s; simp [D,g]
    rw [he, ← Measure.map_apply hg (hG.compl.prod MeasurableSet.univ)]
    change ((zeroLaw σ p).restrict (observationWindow W)).map (fun s => (senderMark s, s.1.2)) _ = _
    rw [reference_map_window_senderObservation σ p hW, Measure.prod_prod, Measure.restrict_apply_univ]
  have hAll : μ univ = mass := by
    have hle := reference_sender_lintegral σ p hW (f := fun _ => 1) measurable_const
    simpa only [lintegral_const, measure_univ, one_mul] using hle
  have hbad : (∫⁻ s in Dᶜ, f s ∂μ) ≤ ENNReal.ofReal ((B + r) ^ 2) * (senderLaw σ p Gᶜ * mass) := by
    rw [← hMass, ← setLIntegral_const]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_of_ae hEae, ae_restrict_of_ae hzcap] with s hs hc
    have hV : ‖s.2.2‖ ≤ B + r := by
      have htri := norm_add_le (s.2.2 - s.1.2) s.1.2
      rw [sub_add_cancel] at htri
      exact htri.trans (add_le_add hc (hr _ hs))
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) hV 2)
  have hδ : (∫⁻ s, fd s ∂μ) = senderEnergy σ a h p * mass := by
    exact reference_sender_lintegral σ p hW (f := fun m => ENNReal.ofReal (‖clippedShift a h m‖ ^ 2))
      (by fun_prop)
  have hfYoung : ∀ᵐ s ∂μ.restrict D, f s ≤ L * fs s + C * (fd s + b) := by
    filter_upwards [ae_restrict_of_ae hEae] with s hs
    have h := ENNReal.ofReal_le_ofReal (receiver_young a β h lam r hlam hb hb' s (hr _ hs))
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by positivity : 0 ≤ 1 + lam),
      ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * (1 + lam⁻¹)), ENNReal.ofReal_add (sq_nonneg _) (by positivity)] at h
    exact h
  have hgood : (∫⁻ s in D, f s ∂μ) ≤ L * (∫⁻ s in D, fs s ∂μ) + C * ((senderEnergy σ a h p + b) * mass) := by
    calc
      _ ≤ ∫⁻ s in D, L * fs s + C * (fd s + b) ∂μ := lintegral_mono_ae hfYoung
      _ = L * (∫⁻ s in D, fs s ∂μ) + C * ((∫⁻ s in D, fd s ∂μ) + b * μ D) := by
        have hm : Measurable (fun s => fd s + b) := hfd.add measurable_const
        have hl : Measurable (fun s => L * fs s) := measurable_const.mul hfs
        rw [lintegral_add_left hl, lintegral_const_mul _ hfs,
          lintegral_const_mul _ hm, lintegral_add_left hfd, setLIntegral_const]
      _ ≤ _ := by
        rw [add_mul]
        have hdM : μ D ≤ mass := (measure_mono (subset_univ D)).trans_eq hAll
        exact add_le_add le_rfl (mul_le_mul' le_rfl (add_le_add ((lintegral_mono_set (subset_univ D)).trans_eq
          (by simpa using hδ)) (mul_le_mul' le_rfl hdM)))
  have hJS : J * (∫⁻ s in D, fs s ∂μ) ≤ retainedTracking σ a β h p := by
    change J * (∫⁻ s, fs s ∂((zeroLaw σ p).restrict E).restrict D) ≤ _
    rw [Measure.restrict_restrict hD]
    exact good_tracking_compare σ a β h z r p hW hr
  have htotal : centralReceiverSquare p W ≤ L * (∫⁻ s in D, fs s ∂μ) + err := by
    rw [centralReceiverSquare_eq_reference σ p hW]
    change (∫⁻ s, f s ∂μ) ≤ _
    rw [← lintegral_add_compl f hD]
    refine (add_le_add hgood hbad).trans_eq ?_
    unfold err
    rw [mul_add]
    ac_rfl
  have hJ₁ : J ≤ 1 := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (likelihoodFactor_le_one hr₀ (by positivity))
  calc
    _ ≤ J * (L * (∫⁻ s in D, fs s ∂μ) + err) := mul_le_mul' le_rfl htotal
    _ = L * (J * (∫⁻ s in D, fs s ∂μ)) + J * err := by rw [mul_add, mul_left_comm J L]
    _ ≤ _ := add_le_add (mul_le_mul' le_rfl hJS) (mul_le_of_le_one_left' hJ₁)

#print axioms centralReceiverSquare_le_tracking

end Journal.Annulus
