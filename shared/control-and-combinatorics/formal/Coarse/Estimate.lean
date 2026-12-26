import Coarse.Noise
import Coarse.Source
import ComparisonBound.Baseline

namespace Journal.Coarse

open Journal.Gaussian Journal.Comparison Journal.ComparisonBound Journal.Posterior MeasureTheory
open scoped ENNReal InnerProductSpace

variable {d : ℕ}

def slopeBound (σ : ℝ) : ℝ := 2 * (1 + 4 * σ ^ 2)

def coarseConstant (σ L : ℝ) : ℝ := 4 + 2 * slopeBound σ ^ 2 + 2 * L ^ 2

noncomputable def keptSenderSquare (σ a h : ℝ) (p : NonSignalingPolicy d) : ℝ :=
  ∫ m, ‖clippedShift a h m‖ ^ 2 ∂senderLaw σ p

noncomputable def keptTrackingSquare (σ a β h : ℝ) (p : NonSignalingPolicy d) : ℝ :=
  ∫ s in retained a h, ‖centeredOffset β (clippedShift a h) s‖ ^ 2 ∂clippedLaw σ a h p

noncomputable def discardedSenderSquare (σ a h : ℝ) (p : NonSignalingPolicy d) : ℝ :=
  ∫ s in discarded d a h, ‖displacement a s‖ ^ 2 ∂actualLaw σ p

noncomputable def discardedTrackingSquare (σ a h : ℝ) (p : NonSignalingPolicy d) : ℝ :=
  ∫ s in discarded d a h, ‖s.2.1 - s.2.2‖ ^ 2 ∂actualLaw σ p

noncomputable def discardedSourceSquare (σ a h : ℝ) (p : NonSignalingPolicy d) : ℝ :=
  ∫ s in discarded d a h, ‖s.1.1‖ ^ 2 ∂actualLaw σ p

noncomputable def coarsePenalty (σ t a β h ε : ℝ) (p : NonSignalingPolicy d) : ℝ :=
  (t / 2) * (keptSenderSquare σ a h p + discardedSenderSquare σ a h p) +
    (1 - ε) * keptTrackingSquare σ a β h p + discardedTrackingSquare σ a h p

private theorem capCorrection_absorbed_pointwise (A L t a β h B : ℝ)
    (hL : 0 ≤ L) (ht : 0 ≤ t) (ht₁ : t ≤ 1) (ha : 0 ≤ a) (ha' : a ≤ A * t)
    (hh : 0 ≤ h) (hlinear : capLinear d B * a ≤ L * t * h)
    (hconst : capConstant d B β ≤ t / 8 * h ^ 2) {s : Transcript d} (hs : s ∈ discarded d a h) :
    2 * ‖a • s.1.1‖ ^ 2 + capLinear d B * ‖a • s.1.1‖ + capConstant d B β ≤
      t / 4 * ‖displacement a s‖ ^ 2 + (2 * A ^ 2 + 2 * L ^ 2) * t * ‖s.1.1‖ ^ 2 := by
  let x := ‖s.1.1‖
  let v := ‖displacement a s‖
  have hx : 0 ≤ x := norm_nonneg _
  have hv : 0 ≤ v := norm_nonneg _
  have hhv : h ≤ v := ((mem_discarded_iff a h s).mp hs).le
  have ha₂ : a ^ 2 ≤ A ^ 2 * t := by
    calc
      _ ≤ (A * t) ^ 2 := pow_le_pow_left₀ ha ha' _
      _ = A ^ 2 * (t * t) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_of_le_one_right ht ht₁) (sq_nonneg _)
  have hquad : 2 * ‖a • s.1.1‖ ^ 2 ≤ 2 * A ^ 2 * t * x ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha, mul_pow]
    change 2 * (a ^ 2 * x ^ 2) ≤ _
    nlinarith only [mul_le_mul_of_nonneg_right ha₂ (sq_nonneg x)]
  have hlin : capLinear d B * ‖a • s.1.1‖ ≤ t / 8 * v ^ 2 + 2 * L ^ 2 * t * x ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha]
    change capLinear d B * (a * x) ≤ _
    have h := mul_le_mul_of_nonneg_right (hlinear.trans
      (mul_le_mul_of_nonneg_left hhv (mul_nonneg hL ht))) hx
    have hsq : L * v * x ≤ v ^ 2 / 8 + 2 * L ^ 2 * x ^ 2 := by
      nlinarith [sq_nonneg (v / 2 - 2 * L * x)]
    linarith only [h, mul_le_mul_of_nonneg_left hsq ht]
  have hconst' := hconst.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hh hhv 2) (by positivity : 0 ≤ t / 8))
  linarith only [hquad, hlin, hconst']

private theorem capCorrection_absorbed_integral (σ A L t a β h B : ℝ) (p : NonSignalingPolicy d)
    (hL : 0 ≤ L) (ht : 0 ≤ t) (ht₁ : t ≤ 1) (ha : 0 ≤ a) (ha' : a ≤ A * t)
    (hh : 0 ≤ h) (hlinear : capLinear d B * a ≤ L * t * h)
    (hconst : capConstant d B β ≤ t / 8 * h ^ 2) (hm : FiniteActionMoments σ p) :
    (∫ m in discardedMark d a h,
      (2 * ‖a • m.1‖ ^ 2 + capLinear d B * ‖a • m.1‖ + capConstant d B β) ∂senderLaw σ p) ≤
      (t / 4) * discardedSenderSquare σ a h p +
        (2 * A ^ 2 + 2 * L ^ 2) * t * discardedSourceSquare σ a h p := by
  let μ := actualLaw σ p
  let W : SenderMark d → ℝ := fun m =>
    2 * ‖a • m.1‖ ^ 2 + capLinear d B * ‖a • m.1‖ + capConstant d B β
  have hW : Measurable W := by unfold W; fun_prop
  have hV : Integrable (fun s => ‖displacement a s‖ ^ 2) μ :=
    (actual_memLp_displacement σ a p hm).integrable_norm_pow (by decide)
  have hX : Integrable (fun s => ‖s.1.1‖ ^ 2) μ :=
    (actual_memLp_source σ p).integrable_norm_pow (by decide)
  have hU := (actual_memLp_source σ p).const_smul a
  have hU₂ : Integrable (fun s => ‖a • s.1.1‖ ^ 2) μ := hU.integrable_norm_pow (by decide)
  have hU₁ : Integrable (fun s => ‖a • s.1.1‖) μ := (hU.integrable (by norm_num)).norm
  have hI : Integrable (fun s => W (senderMark s)) μ :=
    ((hU₂.const_mul 2).add (hU₁.const_mul (capLinear d B))).add (integrable_const _)
  have hWmap := integral_discarded_senderMark σ a h p measurable_snd hW
  rw [law_actual σ p] at hWmap
  change (∫ m in discardedMark d a h, W m ∂senderLaw σ p) ≤ _
  rw [← hWmap]
  have h := setIntegral_mono_on hI.restrict
    ((hV.const_mul (t / 4)).add (hX.const_mul ((2 * A ^ 2 + 2 * L ^ 2) * t))).restrict
    (measurableSet_discarded a h) fun _ hs =>
      capCorrection_absorbed_pointwise A L t a β h B hL ht ht₁ ha ha' hh hlinear hconst hs
  simp only [Pi.add_apply] at h
  rw [integral_add (hV.const_mul _).restrict (hX.const_mul _).restrict,
    integral_const_mul, integral_const_mul] at h
  exact h

private theorem gain_bounds (q : ℝ) : 0 ≤ gain q ∧ gain q ≤ 1 := by
  constructor
  · exact div_nonneg (sq_nonneg _) (variance_pos _).le
  · exact (div_le_iff₀ (variance_pos _)).2 (by unfold variance; linarith)

theorem cap_coefficients_of_scale (σ t h B K : ℝ) (ht : 0 < t)
    (hh : 0 ≤ h) (hB : 0 ≤ B) (hscale : B + 1 ≤ K * h)
    (hsmall : 16 * (slopeBound σ ^ 2 * σ ^ 2) * K * (1 + 2 * noiseSquare d) * t ≤ h) :
    capLinear d B * affineSlope σ t ≤ (2 * slopeBound σ * K * (1 + noiseSquare d)) * t * h ∧
      capConstant d B (gain (affineSlope σ t * σ)) ≤ t / 8 * h ^ 2 := by
  let A := slopeBound σ
  let a := affineSlope σ t
  let β := gain (a * σ)
  let M := noiseSquare d
  have hA : 0 ≤ A := by unfold A slopeBound; positivity
  have hM : 0 ≤ M := noiseSquare_nonneg d
  obtain ⟨ha,ha'⟩ := affineSlope_linear_bound σ ht
  obtain ⟨hb,hb'⟩ := gain_bounds (a * σ)
  have ha_le : a ≤ A * t := ha'
  have hb₂ : β ≤ (A ^ 2 * σ ^ 2) * t ^ 2 := by
    have ha₂ := pow_le_pow_left₀ (show 0 ≤ a from ha) ha_le 2
    calc
      β ≤ (a * σ) ^ 2 := div_le_self (sq_nonneg _) (by unfold variance; linarith [sq_nonneg (a * σ)])
      _ ≤ (A ^ 2 * σ ^ 2) * t ^ 2 := by
        rw [mul_pow]
        nlinarith only [mul_le_mul_of_nonneg_right ha₂ (sq_nonneg σ)]
  constructor
  · have hL₀ : 0 ≤ 2 * (B + 1 + M) := by positivity
    change 2 * (B + 1 + M) * a ≤ (2 * A * K * (1 + M)) * t * h
    calc
      _ ≤ 2 * (B + 1 + M) * (A * t) := mul_le_mul_of_nonneg_left ha_le hL₀
      _ ≤ 2 * ((K * h) * (1 + M)) * (A * t) := by
        gcongr
        calc
          _ ≤ (B + 1) * (1 + M) := by nlinarith [mul_nonneg hB hM]
          _ ≤ _ := mul_le_mul_of_nonneg_right hscale (by positivity)
      _ = _ := by ring
  · have hbB : β ^ 2 ≤ β * (B + 1) := by nlinarith [mul_nonneg hb hB, mul_nonneg hb (sub_nonneg.mpr hb')]
    have hbB' : β * B ≤ β * (B + 1) := by nlinarith
    have hc : capConstant d B β ≤ 2 * β * (B + 1) * (1 + 2 * M) := by
      change 2 * β * B + (2 * β ^ 2 + 2 * β * (B + 1)) * M ≤ _
      linarith only [hbB', mul_le_mul_of_nonneg_right hbB hM]
    calc
      _ ≤ 2 * β * (B + 1) * (1 + 2 * M) := hc
      _ ≤ 2 * ((A ^ 2 * σ ^ 2) * t ^ 2) * (K * h) * (1 + 2 * M) := by
        gcongr
      _ ≤ _ := by
        have he := mul_le_mul_of_nonneg_right hsmall (show 0 ≤ t * h / 8 by positivity)
        change (16 * (A ^ 2 * σ ^ 2) * K * (1 + 2 * M) * t) * (t * h / 8) ≤ _ at he
        linarith only [he]

set_option maxHeartbeats 700000 in
/-- Both retained and discarded sender penalties survive, with an explicit
discarded-source error. The two numerical cap conditions are sufficient at
any finite parameters. -/
theorem policyCost_coarse_source (σ t h ε B L : ℝ) (p : NonSignalingPolicy d)
    (ht : 0 < t) (ht₁ : t ≤ 1) (hh : 0 ≤ h) (hε : 0 < ε)
    (hB₀ : 0 ≤ B) (hL : 0 ≤ L) (hm : FiniteActionMoments σ p)
    (hB : ∀ᵐ s ∂staticLaw σ p, ‖s.2.2 - s.1.2‖ ≤ B)
    (hlinear : capLinear d B * affineSlope σ t ≤ L * t * h)
    (hconst : capConstant d B (gain (affineSlope σ t * σ)) ≤ t / 8 * h ^ 2) :
    let a := affineSlope σ t
    let β := gain (a * σ)
    coarsePenalty σ t a β h ε p ≤
      (policyCost σ t p).toReal - (affineValue d σ t).toReal +
        coarseConstant σ L * t * discardedSourceSquare σ a h p + sourceTailCost d σ t a β h ε := by
  let a := affineSlope σ t
  let β := gain (a * σ)
  let A := slopeBound σ
  obtain ⟨ha, ha'⟩ := affineSlope_linear_bound σ ht
  obtain ⟨hb, hb'⟩ := gain_bounds (a * σ)
  have haeff : |a - 1| ≤ 1 := by
    obtain ⟨⟨h₀,h₂⟩,_⟩ := affineSlope_spec σ ht.le
    exact abs_le.mpr ⟨by linarith [show 0 ≤ a from h₀], by linarith [show a ≤ 2 from h₂]⟩
  have hc := discarded_correction_integral_lower σ a β h B p hB₀ hb hb' hB
  have hcap := capCorrection_absorbed_integral σ A L t a β h B p hL ht.le ht₁ ha ha' hh hlinear hconst hm
  have hT := tailEffort_integral_lower σ t a h p ht.le haeff hm
  have hmain := policyCost_affineValue_clipped_lower σ t h ε B p ht.le hh hε hm hB
  have hf (s : Transcript d) : actualTailIncrement t a s = tailEffort t a s + ‖s.2.1 - s.2.2‖ ^ 2 := rfl
  have htV : Integrable (fun s => ‖s.2.1 - s.2.2‖ ^ 2) (actualLaw σ p) :=
    ((actual_memLp_outputs σ p hm).1.sub (actual_memLp_outputs σ p hm).2).integrable_norm_pow (by decide)
  have he : (∫ s in discarded d a h, actualTailIncrement t a s ∂actualLaw σ p) =
      (∫ s in discarded d a h, tailEffort t a s ∂actualLaw σ p) + discardedTrackingSquare σ a h p := by
    simp_rw [hf]
    exact integral_add (tailEffort_integrable σ t a p hm).restrict htV.restrict
  change (t / 2) * keptSenderSquare σ a h p + (1 - ε) * keptTrackingSquare σ a β h p +
    (∫ s in discarded d a h, actualTailIncrement t a s ∂actualLaw σ p) +
    (∫ s in discarded d a h, discardedCorrection a β s ∂clippedLaw σ a h p) -
    sourceTailCost d σ t a β h ε ≤ (policyCost σ t p).toReal - (affineValue d σ t).toReal at hmain
  rw [he] at hmain
  change (3 * t / 4) * discardedSenderSquare σ a h p - 4 * t * discardedSourceSquare σ a h p ≤ _ at hT
  change coarsePenalty σ t a β h ε p ≤ _
  unfold coarsePenalty coarseConstant
  change _ ≤ _ + (4 + 2 * A ^ 2 + 2 * L ^ 2) * t * _ + _
  linarith only [hc, hcap, hT, hmain]

theorem coarsePenalty_nonneg (σ t a β h ε : ℝ) (p : NonSignalingPolicy d)
    (ht : 0 ≤ t) (hε : ε ≤ 1) : 0 ≤ coarsePenalty σ t a β h ε p := by
  have h₁ : 0 ≤ keptSenderSquare σ a h p := integral_nonneg (fun _ => sq_nonneg _)
  have h₂ : 0 ≤ keptTrackingSquare σ a β h p := integral_nonneg (fun _ => sq_nonneg _)
  have h₃ : 0 ≤ discardedSenderSquare σ a h p := integral_nonneg (fun _ => sq_nonneg _)
  have h₄ : 0 ≤ discardedTrackingSquare σ a h p := integral_nonneg (fun _ => sq_nonneg _)
  have : 0 ≤ 1 - ε := sub_nonneg.mpr hε
  unfold coarsePenalty
  positivity

set_option maxHeartbeats 700000 in
/-- A policy no more expensive than the affine optimum has a uniformly
bounded discarded-displacement second moment, hence a `1 / h²` mass bound. -/
theorem discarded_mass_sq_le_of_cost_le_affine (σ t h : ℝ) (p : NonSignalingPolicy d)
    (ht : 0 < t) (hh : 0 ≤ h) (hm : FiniteActionMoments σ p)
    (hcost : (policyCost σ t p).toReal ≤ (affineValue d σ t).toReal) :
    h ^ 2 * (actualLaw σ p).real (discarded d (affineSlope σ t) h) ≤
      2 * ((d : ℝ) * σ ^ 2 + ∫ x : Signal d, ‖x‖ ^ 2 ∂sourceLaw d σ) := by
  let a := affineSlope σ t
  let μ := actualLaw σ p
  let X : Transcript d → Signal d := fun s => s.1.1
  let U : Transcript d → Signal d := fun s => s.2.1
  let V : Transcript d → Signal d := fun s => s.2.2
  obtain ⟨⟨ha,ha'⟩,hmin⟩ := affineSlope_spec σ ht.le
  have hα : |1 - a| ≤ 1 := abs_le.mpr ⟨by linarith [show a ≤ 2 from ha'], by linarith [show 0 ≤ a from ha]⟩
  have hX : MemLp X 2 μ := actual_memLp_source σ p
  have hU : MemLp U 2 μ := (actual_memLp_outputs σ p hm).1
  have hV : MemLp V 2 μ := (actual_memLp_outputs σ p hm).2
  have hX₂ : Integrable (fun s => ‖X s‖ ^ 2) μ := hX.integrable_norm_pow (by decide)
  have hUX : Integrable (fun s => ‖U s - X s‖ ^ 2) μ := (hU.sub hX).integrable_norm_pow (by decide)
  have hUV : Integrable (fun s => ‖U s - V s‖ ^ 2) μ := (hU.sub hV).integrable_norm_pow (by decide)
  have hI : Integrable (sampleCost t Prod.snd) μ := (hUX.const_mul t).add hUV
  have hE : t * (∫ s, ‖U s - X s‖ ^ 2 ∂μ) ≤ (policyCost σ t p).toReal := by
    rw [← integral_const_mul, ← actual_integral_sampleCost_eq_policyCost σ t p ht.le hm]
    exact integral_mono (hUX.const_mul t) hI (fun s => le_add_of_nonneg_right (sq_nonneg ‖U s - V s‖))
  have hbase : (affineValue d σ t).toReal ≤ t * ((d : ℝ) * σ ^ 2) := by
    rw [Journal.LinearControl.affineValue_toReal_eq d σ t ht.le, mul_comm t]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simpa [affineScalar] using hmin 0
  have hUVX : (∫ s, ‖U s - X s‖ ^ 2 ∂μ) ≤ (d : ℝ) * σ ^ 2 :=
    le_of_mul_le_mul_left (hE.trans (hcost.trans hbase)) ht
  have hsrc : (∫ s, ‖X s‖ ^ 2 ∂μ) = ∫ x : Signal d, ‖x‖ ^ 2 ∂sourceLaw d σ := by
    have hXm : Measurable X := by unfold X; fun_prop
    have hmap : μ.map X = sourceLaw d σ := actual_map_source σ p
    rw [← hmap, integral_map hXm.aemeasurable (by fun_prop)]
  have hD : Integrable (fun s => ‖displacement a s‖ ^ 2) μ :=
    (actual_memLp_displacement σ a p hm).integrable_norm_pow (by decide)
  have hp (s : Transcript d) : ‖displacement a s‖ ^ 2 ≤ 2 * ‖U s - X s‖ ^ 2 + 2 * ‖X s‖ ^ 2 := by
    have he : displacement a s = (U s - X s) + (1 - a) • X s := by
      unfold displacement U X
      simp only [sub_smul, one_smul]
      abel
    have hn : ‖displacement a s‖ ≤ ‖U s - X s‖ + ‖X s‖ := by
      rw [he]
      refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
      rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_right hα (norm_nonneg (X s))).trans_eq (one_mul _)
    exact (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans (by nlinarith [sq_nonneg (‖U s - X s‖ - ‖X s‖)])
  have hi := integral_mono hD ((hUX.const_mul 2).add (hX₂.const_mul 2)) hp
  simp only [Pi.add_apply] at hi
  rw [integral_add (hUX.const_mul 2) (hX₂.const_mul 2), integral_const_mul, integral_const_mul, hsrc] at hi
  have hmass := setIntegral_mono_on (integrable_const (h ^ 2)) hD.restrict (measurableSet_discarded a h)
    (fun s hs => pow_le_pow_left₀ hh ((mem_discarded_iff a h s).mp hs).le 2)
  rw [setIntegral_const, smul_eq_mul, mul_comm] at hmass
  have hpart := setIntegral_le_integral (s := discarded d a h) hD (ae_of_all _ fun _ => sq_nonneg _)
  change h ^ 2 * μ.real (discarded d a h) ≤ _
  linarith only [hmass, hpart, hi, hUVX]

set_option maxHeartbeats 700000 in
/-- The finite coarse estimate and gain upper bound with the Gaussian
`q log (e/q)` term. The constant is uniform in the strategy and threshold. -/
theorem policyCost_coarse_log (d : ℕ) (σ L : ℝ) (hL : 0 ≤ L) :
    ∃ C > (0 : ℝ), ∀ (t h ε B : ℝ) (p : NonSignalingPolicy d),
      0 < t → t ≤ 1 → 0 ≤ h → 0 < ε → ε ≤ 1 → 0 ≤ B → FiniteActionMoments σ p →
      (∀ᵐ s ∂staticLaw σ p, ‖s.2.2 - s.1.2‖ ≤ B) →
      capLinear d B * affineSlope σ t ≤ L * t * h →
      capConstant d B (gain (affineSlope σ t * σ)) ≤ t / 8 * h ^ 2 →
      let a := affineSlope σ t
      let β := gain (a * σ)
      let q := (actualLaw σ p).real (discarded d a h)
      (affineValue d σ t).toReal - (policyCost σ t p).toReal + coarsePenalty σ t a β h ε p ≤
        C * t * (q * Real.log (Real.exp 1 / q)) + sourceTailCost d σ t a β h ε := by
  obtain ⟨K,hK,hsource⟩ := actual_source_square_event_log d σ
  have hC : 0 < coarseConstant σ L := by unfold coarseConstant; positivity
  refine ⟨coarseConstant σ L * K, by positivity, fun t h ε B p ht ht₁ hh hε _ hB₀ hm hB hlin hconst => ?_⟩
  let a := affineSlope σ t
  let q := (actualLaw σ p).real (discarded d a h)
  have hm₂ : discardedSourceSquare σ a h p ≤ K * (q * Real.log (Real.exp 1 / q)) :=
    hsource p (discarded d a h)
  have hbudget := mul_le_mul_of_nonneg_left hm₂ (show 0 ≤ coarseConstant σ L * t by positivity)
  have hcoarse := policyCost_coarse_source σ t h ε B L p ht ht₁ hh hε hB₀ hL hm hB hlin hconst
  dsimp only at hcoarse ⊢
  linarith only [hcoarse, hbudget]

#print axioms policyCost_coarse_source
#print axioms policyCost_coarse_log
#print axioms cap_coefficients_of_scale
#print axioms discarded_mass_sq_le_of_cost_le_affine

end Journal.Coarse
