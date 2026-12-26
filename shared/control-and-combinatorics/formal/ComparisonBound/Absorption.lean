import ComparisonBound.Gaussian
import Comparison.Cost

namespace Journal.ComparisonBound

open Journal.Gaussian Journal.Comparison Journal.Posterior MeasureTheory Set
open scoped ENNReal InnerProductSpace

variable {d : ℕ}

private theorem gain_bound (q : ℝ) : |1 - gain q| ≤ 1 := by
  have hp := variance_pos q
  have h₁ : gain q ≤ 1 := (div_le_iff₀ hp).mpr (by unfold variance; linarith)
  have h₀ : 0 ≤ gain q := div_nonneg (sq_nonneg _) hp.le
  rw [abs_of_nonneg (sub_nonneg.mpr h₁)]
  linarith

private theorem affineWeight_integrable (σ a β : ℝ) :
    Integrable (fun x : Signal d => β ^ 2 + ‖a • x‖ ^ 2) (sourceLaw d σ) :=
  (integrable_const _).add
    (((source_memLp_two d σ).const_smul a).integrable_norm_pow (by decide))

private theorem senderWeight_integrable (σ a β : ℝ) (p : NonSignalingPolicy d) :
    Integrable (fun m : SenderMark d => β ^ 2 + ‖a • m.1‖ ^ 2) (senderLaw σ p) := by
  have hi := affineWeight_integrable (d := d) σ a β
  rw [← senderLaw_map_source σ p] at hi
  exact (integrable_map_measure (by fun_prop) measurable_fst.aemeasurable).mp hi

private theorem displacementWeight_integrable (σ a β h : ℝ) (p : NonSignalingPolicy d)
    {δ : SenderMark d → Signal d} (hδ : Measurable δ) (hδb : ∀ m, ‖δ m‖ ≤ h) :
    Integrable (fun m => (β ^ 2 + ‖a • m.1‖ ^ 2) * ‖δ m‖ ^ 2) (senderLaw σ p) := by
  refine ((senderWeight_integrable σ a β p).const_mul (h ^ 2)).mono' (by fun_prop)
    (ae_of_all _ fun m => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), mul_comm (h ^ 2)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hδb _) _) (by positivity)

theorem correction_eq_noiseCorrection (a β : ℝ) (δ : SenderMark d → Signal d) (s : Transcript d) :
    correction a β δ s = noiseCorrection β (a • s.1.1) (δ (senderMark s))
      (noise (shiftedAction a δ) s) := by
  have hz : (1 - β) • (a • s.1.1) - β • (noise (shiftedAction a δ) s + δ (senderMark s)) =
      zeroResidual a β s := by
    simp only [noise, shiftedAction, affineAction, senderMark, zeroResidual,
      sub_smul, one_smul, smul_add, smul_sub]
    abel
  unfold correction noiseCorrection
  rw [hz]
  rfl

set_option maxHeartbeats 2200000 in
/-- Integrate the conditional bound against the actual sender marginal.
No assumptions on the receiver moments are needed for this estimate. -/
theorem correction_integral_sq_le (σ a β h : ℝ) (p : NonSignalingPolicy d)
    (hβ : |1 - β| ≤ 1) (hh : 0 ≤ h)
    {δ : SenderMark d → Signal d} (hδ : Measurable δ) (hδb : ∀ m, ‖δ m‖ ≤ h) :
    (∫ s, ‖correction a β δ s‖ ^ 2 ∂law σ p (shiftedAction a δ)) ≤
      gaussianConstant d h * (∫ m : SenderMark d, (β ^ 2 + ‖a • m.1‖ ^ 2) * ‖δ m‖ ^ 2 ∂senderLaw σ p) := by
  let c := shiftedAction a δ
  let μ := law σ p c
  let ν := senderLaw σ p
  let f : Transcript d → ℝ := fun s => ‖correction a β δ s‖ ^ 2
  let F : SenderMark d × Signal d → ℝ≥0∞ := fun z =>
    ENNReal.ofReal (‖noiseCorrection β (a • z.1.1) (δ z.1) z.2‖ ^ 2)
  let C := gaussianConstant d h
  let W : SenderMark d → ℝ := fun m => (β ^ 2 + ‖a • m.1‖ ^ 2) * ‖δ m‖ ^ 2
  have hC : 0 ≤ C := gaussianConstant_nonneg d h
  have hF : Measurable F := by unfold F; fun_prop
  have hW : Integrable W ν := displacementWeight_integrable σ a β h p hδ hδb
  have hWpos (m : SenderMark d) : 0 ≤ W m := by unfold W; positivity
  have hi : Integrable f μ :=
    (law_memLp_correction_of_bound σ a β h p hδ hh hδb).integrable_norm_pow (by decide)
  have he : (fun s => ENNReal.ofReal (f s)) = fun s => F (senderNoise c s) := by
    funext s
    exact congrArg (fun z : Signal d => ENNReal.ofReal (‖z‖ ^ 2)) (correction_eq_noiseCorrection a β δ s)
  change (∫ s, f s ∂μ) ≤ C * ∫ m, W m ∂ν
  have hpos : 0 ≤ C * ∫ m, W m ∂ν := mul_nonneg hC (integral_nonneg hWpos)
  apply (ENNReal.ofReal_le_ofReal_iff hpos).mp
  rw [← integral_const_mul, ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => sq_nonneg _), he,
    ofReal_integral_eq_lintegral_ofReal (hW.const_mul C) (ae_of_all _ fun m => mul_nonneg hC (hWpos m))]
  have hc : Measurable c := measurable_shiftedAction a hδ
  rw [law_lintegral_senderNoise σ p hc hF, lintegral_prod _ hF.aemeasurable]
  exact lintegral_mono fun m => noise_lintegral_correction_sq β h hβ hh (a • m.1) (δ m) (hδb m)

theorem clippedShift_norm_le (a h : ℝ) (hh : 0 ≤ h) (m : SenderMark d) :
    ‖clippedShift a h m‖ ≤ h := by
  unfold clippedShift
  split_ifs with hm
  · exact hm
  · simpa using hh

/-- The large-source part of the weighted correction, expressed solely in
terms of the Gaussian source, with its exact finite threshold. -/
def sourceCutoff (d : ℕ) (t a β h ε : ℝ) : Set (Signal d) :=
  {x | t * ε / 2 < gaussianConstant d h * (β ^ 2 + ‖a • x‖ ^ 2)}

theorem measurableSet_sourceCutoff (d : ℕ) (t a β h ε : ℝ) :
    MeasurableSet (sourceCutoff d t a β h ε) := measurableSet_lt measurable_const (by fun_prop)

noncomputable def sourceTailCost (d : ℕ) (σ t a β h ε : ℝ) : ℝ :=
  gaussianConstant d h * h ^ 2 / ε *
    ∫ x in sourceCutoff d t a β h ε, (β ^ 2 + ‖a • x‖ ^ 2) ∂sourceLaw d σ

set_option maxHeartbeats 600000 in
/-- Convert a cutoff threshold in squared source norm to an exponential
remainder, uniformly over all policies. The constants depend only on the source. -/
theorem sourceTailCost_exp_bound (d : ℕ) (σ : ℝ) :
    ∃ ρ > (0 : ℝ), ∃ M ≥ (0 : ℝ), ∀ (t a β h ε L : ℝ), 0 < ε →
      gaussianConstant d h * (β ^ 2 + a ^ 2 * L) ≤ t * ε / 2 →
      sourceTailCost d σ t a β h ε ≤
        gaussianConstant d h * h ^ 2 / ε * ((β ^ 2 + 2 * a ^ 2 / ρ) * M * Real.exp (-(ρ * L / 2))) := by
  let := sourceLaw_isGaussian d σ
  obtain ⟨ρ,hρ,hi⟩ := ProbabilityTheory.IsGaussian.exists_integrable_exp_sq (sourceLaw d σ)
  let F : Signal d → ℝ := fun x => Real.exp (ρ * ‖x‖ ^ 2)
  let M := ∫ x, F x ∂sourceLaw d σ
  have hF : Integrable F (sourceLaw d σ) := hi
  have hFpos (x : Signal d) : 0 ≤ F x := (Real.exp_pos _).le
  refine ⟨ρ, hρ, M, integral_nonneg hFpos, fun t a β h ε L hε hcut => ?_⟩
  let C := gaussianConstant d h
  let A := sourceCutoff d t a β h ε
  let K := (β ^ 2 + 2 * a ^ 2 / ρ) * Real.exp (-(ρ * L / 2))
  have hC : 0 ≤ C := gaussianConstant_nonneg d h
  have hK : 0 ≤ K := by unfold K; positivity
  have hl (x : Signal d) (hx : x ∈ A) : L < ‖x‖ ^ 2 := by
    by_contra! hn
    have hm : t * ε / 2 < C * (β ^ 2 + ‖a • x‖ ^ 2) := hx
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at hm
    have hle := mul_le_mul_of_nonneg_left
      (add_le_add (le_refl (β^2)) (mul_le_mul_of_nonneg_left hn (sq_nonneg a))) hC
    exact (not_lt_of_ge (hle.trans hcut)) hm
  have hp (x : Signal d) (hx : x ∈ A) : β ^ 2 + ‖a • x‖ ^ 2 ≤ K * F x := by
    let z := ρ * ‖x‖ ^ 2 / 2
    have hz : 0 ≤ z := by unfold z; positivity
    have hZ : ‖x‖ ^ 2 ≤ (2 / ρ) * Real.exp z := by
      have he : (2 / ρ) * Real.exp z = (2 * Real.exp z) / ρ := by ring
      rw [he, le_div_iff₀ hρ]
      dsimp only [z]
      linarith [Real.add_one_le_exp (ρ * ‖x‖ ^ 2 / 2)]
    have he : Real.exp z ≤ Real.exp (-(ρ * L / 2)) * F x := by
      rw [show F x = Real.exp (ρ * ‖x‖ ^ 2) from rfl, ← Real.exp_add, Real.exp_le_exp]
      dsimp [z]
      linarith [mul_le_mul_of_nonneg_left (hl x hx).le hρ.le]
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    calc
      _ ≤ β ^ 2 * Real.exp z + a ^ 2 * ((2 / ρ) * Real.exp z) :=
        add_le_add (le_mul_of_one_le_right (sq_nonneg _) (Real.one_le_exp_iff.mpr hz))
          (mul_le_mul_of_nonneg_left hZ (sq_nonneg a))
      _ = (β ^ 2 + 2 * a ^ 2 / ρ) * Real.exp z := by ring
      _ ≤ K * F x := by unfold K; rw [mul_assoc]; gcongr
  have hI : (∫ x in A, (β ^ 2 + ‖a • x‖ ^ 2) ∂sourceLaw d σ) ≤
      (β ^ 2 + 2 * a ^ 2 / ρ) * M * Real.exp (-(ρ * L / 2)) := by
    calc
      _ ≤ ∫ x in A, K * F x ∂sourceLaw d σ :=
        setIntegral_mono_on (affineWeight_integrable σ a β).restrict (hF.const_mul K).restrict
          (measurableSet_sourceCutoff d t a β h ε) hp
      _ ≤ ∫ x, K * F x ∂sourceLaw d σ :=
        setIntegral_le_integral (hF.const_mul K) (ae_of_all _ fun x => mul_nonneg hK (hFpos x))
      _ = _ := by rw [integral_const_mul]; change K * M = _; unfold K; ring
  exact mul_le_mul_of_nonneg_left hI (div_nonneg (mul_nonneg hC (sq_nonneg _)) hε.le)

set_option maxHeartbeats 600000 in
/-- The part of the correction spent by Young's inequality has an explicit
source-only remainder and no dependence on receiver actions. -/
theorem clipped_correction_budget (σ t a β h ε : ℝ) (p : NonSignalingPolicy d)
    (hβ : |1 - β| ≤ 1) (ht : 0 ≤ t) (hh : 0 ≤ h) (hε : 0 < ε) :
    (∫ s, ‖correction a β (clippedShift a h) s‖ ^ 2
      ∂law σ p (shiftedAction a (clippedShift a h))) ≤
      t * ε / 2 * (∫ m, ‖clippedShift a h m‖ ^ 2 ∂senderLaw σ p) +
        ε * sourceTailCost d σ t a β h ε := by
  let C := gaussianConstant d h
  let k := t * ε / 2
  let W : Signal d → ℝ := fun x => β ^ 2 + ‖a • x‖ ^ 2
  let A := sourceCutoff d t a β h ε
  let δ := clippedShift (d := d) a h
  let μ := senderLaw σ p
  have hk : 0 ≤ k := by unfold k; positivity
  have hC : 0 ≤ C := gaussianConstant_nonneg d h
  have hδ := measurable_clippedShift (d := d) a h
  have hA := measurableSet_sourceCutoff d t a β h ε
  have hδ₂ : Integrable (fun m => ‖δ m‖ ^ 2) μ :=
    (law_memLp_clippedShift σ a h p hh).integrable_norm_pow (by decide)
  have hweight := displacementWeight_integrable σ a β h p hδ (clippedShift_norm_le a h hh)
  have hi : Integrable (A.indicator W) (sourceLaw d σ) := (affineWeight_integrable σ a β).indicator hA
  have hi' : Integrable (fun m : SenderMark d => A.indicator W m.1) μ := by
    rw [← senderLaw_map_source σ p] at hi
    exact (integrable_map_measure (by fun_prop) measurable_fst.aemeasurable).mp hi
  have hm : (∫ m : SenderMark d, A.indicator W m.1 ∂μ) = ∫ x in A, W x ∂sourceLaw d σ := by
    have hm : Measurable (A.indicator W) := (show Measurable W by unfold W; fun_prop).indicator hA
    rw [← integral_indicator hA, ← senderLaw_map_source σ p,
      integral_map measurable_fst.aemeasurable hm.aestronglyMeasurable]
  have hp (m : SenderMark d) : C * (W m.1 * ‖δ m‖ ^ 2) ≤
      k * ‖δ m‖ ^ 2 + (C * h ^ 2) * A.indicator W m.1 := by
    by_cases hmem : m.1 ∈ A
    · rw [indicator_of_mem hmem]
      have he : C * W m.1 * ‖δ m‖ ^ 2 ≤ C * W m.1 * h ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (clippedShift_norm_le a h hh m) _)
          (mul_nonneg hC (by unfold W; positivity))
      linarith [mul_nonneg hk (sq_nonneg ‖δ m‖)]
    · rw [indicator_of_notMem hmem, mul_zero, add_zero, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_of_not_gt hmem) (sq_nonneg _)
  have hi₂ := integral_mono (hweight.const_mul C)
    ((hδ₂.const_mul k).add (hi'.const_mul (C * h ^ 2))) (fun m => hp m)
  simp only [Pi.add_apply] at hi₂
  rw [integral_const_mul, integral_add (hδ₂.const_mul k) (hi'.const_mul (C * h ^ 2)),
    integral_const_mul, integral_const_mul, hm] at hi₂
  refine (correction_integral_sq_le σ a β h p hβ hh hδ (clippedShift_norm_le a h hh)).trans ?_
  change _ ≤ k * (∫ m, ‖δ m‖ ^ 2 ∂μ) + ε * ((C * h ^ 2 / ε) * ∫ x in A, W x ∂sourceLaw d σ)
  convert hi₂ using 1
  field_simp [hε.ne']

theorem comparisonCost_young_sourceTail (σ t a β h ε : ℝ) (p : NonSignalingPolicy d)
    (hβ : β = gain (a * σ)) (hstat : t * (a - 1) + (1 - β) ^ 2 * a = 0)
    (ht : 0 ≤ t) (hh : 0 ≤ h) (hε : 0 < ε)
    (hr : MemLp (receiverOffset β) 2 (law σ p (shiftedAction a (clippedShift a h))))
    (hr₀ : MemLp (receiverOffset β) 2 (law σ p (affineAction a))) :
    (t / 2) * (∫ m, ‖clippedShift a h m‖ ^ 2 ∂senderLaw σ p) +
      (1 - ε) * (∫ s in retained a h, ‖centeredOffset β (clippedShift a h) s‖ ^ 2
        ∂law σ p (shiftedAction a (clippedShift a h))) +
      (∫ s in (retained a h)ᶜ, ‖receiverOffset β s‖ ^ 2 ∂law σ p (shiftedAction a (clippedShift a h))) -
      sourceTailCost d σ t a β h ε ≤ comparisonCost σ t a p (clippedShift a h) - referenceCost d σ t a β :=
  comparisonCost_young_clipped σ t a β h ε _ p hβ hstat hh hε hr hr₀
    (clipped_correction_budget σ t a β h ε p (hβ.symm ▸ gain_bound (a * σ)) ht hh hε)

#print axioms correction_integral_sq_le
#print axioms clipped_correction_budget
#print axioms sourceTailCost_exp_bound
#print axioms comparisonCost_young_sourceTail

end Journal.ComparisonBound
