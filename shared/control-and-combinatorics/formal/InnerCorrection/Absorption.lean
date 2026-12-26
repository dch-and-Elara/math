import Gaussian.NearGain

namespace Journal.InnerCorrection

open Journal.Gaussian Journal.Comparison Journal.ComparisonBound Journal.Coarse Journal.Posterior
open MeasureTheory Filter Set
open scoped InnerProductSpace Topology

variable {d : ℕ}

/-- The strict source restriction of the discarded event. -/
def smallSource (a h r : ℝ) : Set (Transcript d) :=
  discarded d a h ∩ {s | ‖s.1.1‖ < r}

theorem measurableSet_smallSource (a h r : ℝ) : MeasurableSet (smallSource (d := d) a h r) :=
  (measurableSet_discarded a h).inter (measurableSet_lt (by fun_prop) measurable_const)

theorem discarded_diff_smallSource (a h r : ℝ) :
    discarded d a h \ smallSource a h r = discarded d a h ∩ {s : Transcript d | r ≤ ‖s.1.1‖} := by
  ext s
  change (s ∈ discarded d a h ∧ ¬ (s ∈ discarded d a h ∧ ‖s.1.1‖ < r)) ↔
    s ∈ discarded d a h ∧ r ≤ ‖s.1.1‖
  constructor
  · exact fun ⟨hd, hn⟩ => ⟨hd, le_of_not_gt fun hs => hn ⟨hd, hs⟩⟩
  · exact fun ⟨hd, hs⟩ => ⟨hd, fun h => hs.not_gt h.2⟩

private def smallSourceMark (a h r : ℝ) : Set (SenderMark d) :=
  discardedMark d a h ∩ {m | ‖m.1‖ < r}

private theorem measurableSet_smallSourceMark (a h r : ℝ) : MeasurableSet (smallSourceMark (d := d) a h r) :=
  (measurableSet_discardedMark a h).inter (measurableSet_lt (by fun_prop) measurable_const)

private theorem smallSource_preimage (a h r : ℝ) :
    smallSource (d := d) a h r = senderMark ⁻¹' smallSourceMark a h r := by
  unfold smallSource
  rw [discarded_eq_preimage]
  rfl

private theorem map_smallSource_senderNoise (σ a h r : ℝ) (p : NonSignalingPolicy d)
    {c : SenderMark d → Signal d} (hc : Measurable c) :
    ((law σ p c).restrict (smallSource a h r)).map (senderNoise c) =
      ((senderLaw σ p).restrict (smallSourceMark a h r)).prod (sourceLaw d 1) := by
  have he : smallSource a h r = senderNoise c ⁻¹' (smallSourceMark a h r ×ˢ (univ : Set (Signal d))) := by
    rw [smallSource_preimage]
    ext s
    simp [senderNoise]
  rw [he, ← Measure.restrict_map (measurable_senderNoise hc)
    ((measurableSet_smallSourceMark a h r).prod MeasurableSet.univ), law_map_senderNoise σ p hc,
    Measure.restrict_prod_eq_prod_univ]

private theorem smallSource_mass (σ a h r : ℝ) (p : NonSignalingPolicy d) :
    ((senderLaw σ p).restrict (smallSourceMark a h r)).real univ = (actualLaw σ p).real (smallSource a h r) := by
  have hm : ((actualLaw σ p).restrict (smallSource a h r)).map senderMark =
      (senderLaw σ p).restrict (smallSourceMark a h r) := by
    rw [smallSource_preimage, ← Measure.restrict_map measurable_senderMark (measurableSet_smallSourceMark a h r),
      ← law_actual σ p, law_map_senderMark σ p measurable_snd]
  rw [← hm]
  simp only [Measure.real, Measure.map_apply measurable_senderMark MeasurableSet.univ,
    preimage_univ, Measure.restrict_apply MeasurableSet.univ, univ_inter]

private theorem clipped_correction_abs_le (a β h B : ℝ)
    (hB₀ : 0 ≤ B) (hb : 0 ≤ β) (hb' : β ≤ 1) (s : Transcript d) (hs : s ∈ discarded d a h)
    (hcap : ‖s.2.2 - s.1.2‖ ≤ B) :
    |discardedCorrection a β s| ≤ receiverEnvelope B β (a • s.1.1)
      (noise (shiftedAction a (clippedShift a h)) s) := by
  let c := shiftedAction a (clippedShift (d := d) a h)
  let n := noise c s
  let u := a • s.1.1
  have hbad : ¬ ‖s.2.1 - a • s.1.1‖ ≤ h := (mem_discarded_iff a h s).mp hs |>.not_ge
  have ha : c (senderMark s) = u := by simp [c, u, shiftedAction, affineAction, clippedShift, senderMark, hbad]
  have hy : s.1.2 = u + n := by dsimp [n]; unfold noise; rw [ha]; abel
  have hz : zeroResidual a β s = (1 - β) • u - β • n := by
    change u - β • s.1.2 = _
    rw [hy]
    simp only [sub_smul, one_smul, smul_add]
    abel
  have hr : receiverOffset β s = (s.2.2 - s.1.2) + zeroResidual a β s + n := by
    unfold receiverOffset zeroResidual
    change s.2.2 - β • s.1.2 = (s.2.2 - s.1.2) + (u - β • s.1.2) + n
    rw [hy]
    abel
  unfold discardedCorrection
  rw [hr, hz]
  exact receiver_correction_pointwise B β hB₀ hb hb' u n _ hcap

private theorem conditional_noise_integral (σ a h r : ℝ) (p : NonSignalingPolicy d)
    {c : SenderMark d → Signal d} (hc : Measurable c) {f : Signal d → ℝ} (hf : Measurable f) :
    (∫ s in smallSource a h r, f (noise c s) ∂law σ p c) =
      (actualLaw σ p).real (smallSource a h r) * ∫ n, f n ∂sourceLaw d 1 := by
  have hf' : Measurable (fun z : SenderMark d × Signal d => f z.2) := hf.comp measurable_snd
  calc
    _ = ∫ z : SenderMark d × Signal d, f z.2 ∂((senderLaw σ p).restrict (smallSourceMark a h r)).prod (sourceLaw d 1) := by
      rw [← map_smallSource_senderNoise σ a h r p hc,
        integral_map (measurable_senderNoise hc).aemeasurable hf'.aestronglyMeasurable]
      rfl
    _ = _ := by rw [integral_fun_snd, smallSource_mass, smul_eq_mul]

/-- The clipped-law correction on the strict source restriction is bounded by
    the conditional Gaussian envelope times the physical mass of that event. -/
theorem correction_integral_lower (σ a β h B r : ℝ) (p : NonSignalingPolicy d)
    (ha : 0 ≤ a) (hB₀ : 0 ≤ B) (hb : 0 ≤ β) (hb' : β ≤ 1)
    (hB : ∀ᵐ s ∂Comparison.staticLaw σ p, ‖s.2.2 - s.1.2‖ ≤ B) :
    -((2 * (a * r) ^ 2 + capLinear d B * (a * r) + capConstant d B β) *
      (actualLaw σ p).real (smallSource a h r)) ≤
      ∫ s in smallSource a h r, discardedCorrection a β s ∂clippedLaw σ a h p := by
  let c := shiftedAction a (clippedShift (d := d) a h)
  let E := smallSource (d := d) a h r
  let μ := (law σ p c).restrict E
  let U := a * r
  let C₀ := 2 * U ^ 2 + 2 * (B + 1) * U + 2 * β * B
  let C₁ := 2 * U + 2 * β ^ 2 + 2 * β * (B + 1)
  let H (n : Signal d) := C₀ + C₁ * ‖n‖ ^ 2
  have hc : Measurable c := measurable_shiftedAction a (measurable_clippedShift a h)
  have hH : Measurable H := by unfold H; fun_prop
  have := law_probability σ p hc
  have hInt : Integrable (fun s => H (noise c s)) μ :=
    (integrable_const _).add (((law_memLp_noise σ p hc).integrable_norm_pow (by decide)).const_mul _).restrict
  have hμ : law σ p c ≪ Comparison.staticLaw σ p := withDensity_absolutelyContinuous _ _
  have hl : ∀ᵐ s ∂μ, |discardedCorrection a β s| ≤ H (noise c s) := by
    filter_upwards [ae_restrict_of_ae (hμ.ae_le hB), ae_restrict_mem (measurableSet_smallSource (d := d) a h r)]
      with s hcap hs
    have hu : ‖a • s.1.1‖ ≤ U := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha]
      exact mul_le_mul_of_nonneg_left hs.2.le ha
    refine (clipped_correction_abs_le a β h B hB₀ hb hb' s hs.1 hcap).trans ?_
    unfold receiverEnvelope H C₀ C₁
    gcongr
  have hcorr : Integrable (discardedCorrection a β) μ := by
    apply hInt.mono' (by unfold discardedCorrection; fun_prop)
    simpa only [Real.norm_eq_abs] using hl
  have hlow := integral_mono_ae hInt.neg hcorr (hl.mono fun _ hs => neg_le_of_abs_le hs)
  change (∫ s in E, -H (noise c s) ∂law σ p c) ≤ ∫ s in E, discardedCorrection a β s ∂law σ p c at hlow
  rw [integral_neg, conditional_noise_integral σ a h r p hc hH] at hlow
  have hmean : (∫ n, H n ∂sourceLaw d 1) = 2 * U ^ 2 + capLinear d B * U + capConstant d B β := by
    unfold H
    rw [integral_add (integrable_const _) ((source_square_integrable d 1).const_mul _),
      integral_const, probReal_univ, one_smul, integral_const_mul]
    unfold C₀ C₁ capLinear capConstant noiseSquare
    ring
  change -( (actualLaw σ p).real E * (∫ n, H n ∂sourceLaw d 1)) ≤ _ at hlow
  rw [hmean, mul_comm ((actualLaw σ p).real E)] at hlow
  exact hlow

/-- A lower bound on effort using only the discarded displacement threshold
    and a source cutoff at most one quarter of that threshold. -/
theorem tailEffort_integral_inner_lower (σ t a h r : ℝ) (p : NonSignalingPolicy d)
    (ht : 0 ≤ t) (ha : |a - 1| ≤ 1) (hh : 0 ≤ h) (hrh : r ≤ h / 4)
    (hp : FiniteActionMoments σ p) :
    (t / 2 * h ^ 2) * (actualLaw σ p).real (smallSource a h r) ≤
      ∫ s in smallSource a h r, tailEffort t a s ∂actualLaw σ p := by
  let E := smallSource (d := d) a h r
  have hpoint (s : Transcript d) (hs : s ∈ E) : t / 2 * h ^ 2 ≤ tailEffort t a s := by
    have hv : h ≤ ‖displacement a s‖ := ((mem_discarded_iff a h s).mp hs.1).le
    have hx : ‖s.1.1‖ ≤ h / 4 := hs.2.le.trans hrh
    have hv₂ : h ^ 2 ≤ ‖displacement a s‖ ^ 2 := pow_le_pow_left₀ hh hv 2
    have hx₂ : ‖s.1.1‖ ^ 2 ≤ (h / 4) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hx 2
    have h := tailEffort_pointwise t a ht ha s
    nlinarith only [h, mul_le_mul_of_nonneg_left hv₂ ht, mul_le_mul_of_nonneg_left hx₂ ht]
  have hi := setIntegral_mono_on (integrable_const (t / 2 * h ^ 2))
    (tailEffort_integrable σ t a p hp).restrict (measurableSet_smallSource a h r) hpoint
  rw [integral_const, measureReal_restrict_apply_univ, smul_eq_mul, mul_comm ((actualLaw σ p).real E)] at hi
  exact hi

/-- The actual clipping scale is absorbed uniformly for every sufficiently small positive
    source cutoff. Only finite moments and the receiver cap are needed from near-optimality. -/
theorem eventually_effort_add_correction_nonneg (d : ℕ) (σ : ℝ) :
    ∃ η₀ > (0 : ℝ), ∀ᶠ t in cheapLimit, ∀ p : NonSignalingPolicy d,
      FiniteActionMoments σ p → ReceiverBound p (clipRadius σ t) → ∀ η : ℝ, 0 < η → η ≤ η₀ →
        let a := affineSlope σ t
        let β := gain (a * σ)
        let R := observationScale t
        let S := discarded d a (R / 4) ∩ {s : Transcript d | ‖s.1.1‖ < η * R}
        0 ≤ (∫ s in S, tailEffort t a s ∂actualLaw σ p) +
          ∫ s in S, discardedCorrection a β s ∂clippedLaw σ a (R / 4) p := by
  obtain ⟨L, hL, hcap⟩ := coarse_cap_conditions_eventually d σ
  let A := slopeBound σ
  let P := A + L + 1
  have hA : 0 ≤ A := by unfold A slopeBound; positivity
  have hP : 0 < P := by unfold P; positivity
  let η₀ := 1 / (16 * P)
  have hη₀ : 0 < η₀ := one_div_pos.mpr (by positivity)
  have htpos : ∀ᶠ t in cheapLimit, 0 < t ∧ t < 1 :=
    eventually_cheapLimit_iff.mpr ⟨1, zero_lt_one, fun _ ht ht₁ => ⟨ht, ht₁⟩⟩
  refine ⟨η₀, hη₀, ?_⟩
  filter_upwards [hcap, htpos] with t hcap ⟨ht, ht₁⟩
  intro p hm hB η hη hηle
  let a := affineSlope σ t
  let β := gain (a * σ)
  let R := observationScale t
  let h := R / 4
  let B := clipRadius σ t
  let r := η * R
  let S := smallSource (d := d) a h r
  let q := (actualLaw σ p).real S
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  have hh : 0 ≤ h := by positivity
  have hB₀ : 0 ≤ B := clipRadius_nonneg σ t
  have hr : 0 ≤ r := mul_nonneg hη.le hR
  obtain ⟨ha, ha'⟩ := affineSlope_linear_bound σ ht
  have ha₂ : a ≤ 2 := (affineSlope_spec σ ht.le).1.2
  have haeff : |a - 1| ≤ 1 := abs_le.mpr ⟨by linarith only [ha], by linarith only [ha₂]⟩
  have hb : 0 ≤ β := div_nonneg (sq_nonneg _) (variance_pos _).le
  have hb' : β ≤ 1 := (div_le_iff₀ (variance_pos _)).mpr (by unfold variance; linarith)
  have hηP : P * η ≤ 1 / 16 := by
    have he := (le_div_iff₀ (show 0 < 16 * P by positivity)).mp hηle
    linarith only [he]
  have hηA : A * η ≤ 1 / 16 := (mul_le_mul_of_nonneg_right (by dsimp only [P]; linarith) hη.le).trans hηP
  have hηL : L * η ≤ 1 / 16 := (mul_le_mul_of_nonneg_right (by dsimp only [P]; linarith) hη.le).trans hηP
  have hη₁ : η ≤ 1 / 16 := by
    exact (le_mul_of_one_le_left hη.le (by dsimp only [P]; linarith)).trans hηP
  have hrh : r ≤ h / 4 := by
    dsimp only [r, h]
    linarith only [mul_le_mul_of_nonneg_right hη₁ hR]
  have hAr : A * r ≤ h / 4 := by
    dsimp only [r, h]
    linarith only [mul_le_mul_of_nonneg_right hηA hR]
  have hLr : L * r ≤ h / 4 := by
    dsimp only [r, h]
    linarith only [mul_le_mul_of_nonneg_right hηL hR]
  have hquad : 2 * (a * r) ^ 2 ≤ t / 8 * h ^ 2 := by
    have har : a * r ≤ t * (h / 4) := by
      calc
        _ ≤ (A * t) * r := mul_le_mul_of_nonneg_right ha' hr
        _ = t * (A * r) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hAr ht.le
    calc
      _ ≤ 2 * (t * (h / 4)) ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg ha hr) har 2) (by norm_num)
      _ = t ^ 2 * (h ^ 2 / 8) := by ring
      _ ≤ t * (h ^ 2 / 8) := mul_le_mul_of_nonneg_right
        (by nlinarith only [mul_le_mul_of_nonneg_left ht₁.le ht.le]) (by positivity)
      _ = _ := by ring
  have hlin : capLinear d B * (a * r) ≤ t / 4 * h ^ 2 := by
    calc
      _ = (capLinear d B * a) * r := by ring
      _ ≤ (L * t * h) * r := mul_le_mul_of_nonneg_right hcap.1 hr
      _ = (t * h) * (L * r) := by ring
      _ ≤ (t * h) * (h / 4) := mul_le_mul_of_nonneg_left hLr (mul_nonneg ht.le hh)
      _ = _ := by ring
  have hEnv : 2 * (a * r) ^ 2 + capLinear d B * (a * r) + capConstant d B β ≤ t / 2 * h ^ 2 := by
    have hconst : capConstant d B β ≤ t / 8 * h ^ 2 := hcap.2
    linarith only [hquad, hlin, hconst]
  have hEff : (t / 2 * h ^ 2) * q ≤ ∫ s in S, tailEffort t a s ∂actualLaw σ p :=
    tailEffort_integral_inner_lower σ t a h r p ht.le haeff hh hrh hm
  have hCorr := correction_integral_lower σ a β h B r p ha hB₀ hb hb' (hB.static σ)
  change -((2 * (a * r) ^ 2 + capLinear d B * (a * r) + capConstant d B β) * q) ≤
    ∫ s in S, discardedCorrection a β s ∂clippedLaw σ a h p at hCorr
  have hq : 0 ≤ q := ENNReal.toReal_nonneg
  have hEnv' := mul_le_mul_of_nonneg_right hEnv hq
  change 0 ≤ (∫ s in S, tailEffort t a s ∂actualLaw σ p) +
    ∫ s in S, discardedCorrection a β s ∂clippedLaw σ a h p
  linarith only [hEff, hCorr, hEnv']

theorem near_inner_effort_add_correction_nonneg (d : ℕ) (σ : ℝ) :
    ∃ η₀ > (0 : ℝ), ∀ᶠ t in cheapLimit, ∀ (γ : ℝ) (p : NonSignalingPolicy d),
      NearGain σ γ t p → ∀ η : ℝ, 0 < η → η ≤ η₀ →
        let a := affineSlope σ t
        let β := gain (a * σ)
        let R := observationScale t
        let S := discarded d a (R / 4) ∩ {s : Transcript d | ‖s.1.1‖ < η * R}
        0 ≤ (∫ s in S, tailEffort t a s ∂actualLaw σ p) +
          ∫ s in S, discardedCorrection a β s ∂clippedLaw σ a (R / 4) p := by
  obtain ⟨η₀, hη₀, h⟩ := eventually_effort_add_correction_nonneg d σ
  exact ⟨η₀, hη₀, h.mono fun _ ht _ p hp => ht p hp.moments hp.bounded⟩

theorem exists_near_inner_effort_add_correction_nonneg (d : ℕ) (σ γ : ℝ) :
    ∃ η > (0 : ℝ), ∀ᶠ t in cheapLimit, ∀ p : NonSignalingPolicy d, NearGain σ γ t p →
      let a := affineSlope σ t
      let β := gain (a * σ)
      let R := observationScale t
      let S := discarded d a (R / 4) ∩ {s : Transcript d | ‖s.1.1‖ < η * R}
      0 ≤ (∫ s in S, tailEffort t a s ∂actualLaw σ p) +
        ∫ s in S, discardedCorrection a β s ∂clippedLaw σ a (R / 4) p := by
  obtain ⟨η, hη, h⟩ := near_inner_effort_add_correction_nonneg d σ
  exact ⟨η, hη, h.mono fun _ ht p hp => ht γ p hp η hη le_rfl⟩

end Journal.InnerCorrection

#print axioms Journal.InnerCorrection.correction_integral_lower
#print axioms Journal.InnerCorrection.tailEffort_integral_inner_lower
#print axioms Journal.InnerCorrection.eventually_effort_add_correction_nonneg
#print axioms Journal.InnerCorrection.near_inner_effort_add_correction_nonneg
#print axioms Journal.InnerCorrection.exists_near_inner_effort_add_correction_nonneg
