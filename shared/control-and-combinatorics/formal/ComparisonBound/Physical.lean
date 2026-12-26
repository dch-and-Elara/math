import ComparisonBound.Absorption

namespace Journal.ComparisonBound

open Journal.Gaussian Journal.Comparison Journal.Posterior MeasureTheory Set
open scoped ENNReal InnerProductSpace

variable {d : ℕ}

private theorem integrable_sampleCost (σ t : ℝ) (p : NonSignalingPolicy d)
    {c : SenderMark d → Signal d} (hc : Measurable c)
    (hs : MemLp (fun s => c (senderMark s)) 2 (law σ p c))
    (hr : MemLp (fun s => s.2.2) 2 (law σ p c)) : Integrable (sampleCost t c) (law σ p c) :=
  (((hs.sub (law_memLp_source σ p hc)).integrable_norm_pow (by decide)).const_mul t).add
    ((hs.sub hr).integrable_norm_pow (by decide))

private theorem integrable_actualCost (σ t : ℝ) (p : NonSignalingPolicy d)
    (h : FiniteActionMoments σ p) : Integrable (sampleCost t Prod.snd) (actualLaw σ p) := by
  have hb : (∫⁻ s, ENNReal.ofReal (‖s.2.1‖ ^ 2 + ‖s.2.2‖ ^ 2) ∂actualLaw σ p) < ⊤ := h
  have hi {f : Transcript d → Signal d} (hf : Measurable f)
      (hbound : ∀ s, ‖f s‖ ^ 2 ≤ ‖s.2.1‖ ^ 2 + ‖s.2.2‖ ^ 2) : MemLp f 2 (actualLaw σ p) := by
    refine (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mpr
      ⟨(hf.norm.pow_const _).aestronglyMeasurable,
        (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => sq_nonneg _)).mpr ?_⟩
    exact (lintegral_mono fun s => ENNReal.ofReal_le_ofReal (hbound s)).trans_lt hb
  have hU := hi (f := fun s => s.2.1) (by fun_prop) fun _ => le_add_of_nonneg_right (sq_nonneg _)
  have hV := hi (f := fun s => s.2.2) (by fun_prop) fun _ => le_add_of_nonneg_left (sq_nonneg _)
  rw [← law_actual σ p] at hU hV ⊢
  exact integrable_sampleCost σ t p measurable_snd hU hV

private theorem integrable_comparisonCost (σ t a β h : ℝ) (p : NonSignalingPolicy d)
    (hh : 0 ≤ h) (hr : MemLp (receiverOffset β) 2 (law σ p (shiftedAction a (clippedShift a h)))) :
    Integrable (sampleCost t (shiftedAction a (clippedShift a h)))
      (law σ p (shiftedAction a (clippedShift a h))) := by
  let δ := clippedShift (d := d) a h
  let c := shiftedAction a δ
  let μ := law σ p c
  have hc : Measurable c := measurable_shiftedAction a (measurable_clippedShift a h)
  have hC : MemLp (fun s => c (senderMark s)) 2 μ :=
    ((law_memLp_source σ p hc).const_smul a).add
      (law_memLp_sender σ p hc (law_memLp_clippedShift σ a h p hh))
  have hY : MemLp (fun s => s.1.2) 2 μ := by
    convert (law_memLp_noise σ p hc).add hC using 1
    funext s
    simp [noise]
  have hV : MemLp (fun s => s.2.2) 2 μ := by
    convert hr.add (hY.const_smul β) using 1
    funext s
    simp [receiverOffset]
  exact integrable_sampleCost σ t p hc hC hV

theorem actual_integral_sampleCost_eq_policyCost (σ t : ℝ) (p : NonSignalingPolicy d)
    (ht : 0 ≤ t) (hmom : FiniteActionMoments σ p) :
    (∫ s, sampleCost t Prod.snd s ∂actualLaw σ p) = (policyCost σ t p).toReal := by
  have hpos (s : Transcript d) : 0 ≤ sampleCost t Prod.snd s :=
    add_nonneg (mul_nonneg ht (sq_nonneg _)) (sq_nonneg _)
  have he : policyCost σ t p = ENNReal.ofReal (∫ s, sampleCost t Prod.snd s ∂actualLaw σ p) := by
    rw [ofReal_integral_eq_lintegral_ofReal (integrable_actualCost σ t p hmom) (ae_of_all _ hpos)]
    unfold policyCost
    refine lintegral_congr fun s => ?_
    unfold sampleCost senderMark
    rw [ENNReal.ofReal_add (mul_nonneg ht (sq_nonneg _)) (sq_nonneg _), ENNReal.ofReal_mul ht]
  rw [he, ENNReal.toReal_ofReal (integral_nonneg hpos)]

private noncomputable def affineEffort (t a : ℝ) (s : Transcript d) : ℝ :=
  t * ‖a • s.1.1 - s.1.1‖ ^ 2

private theorem affineEffort_integrable (σ t a : ℝ) (p : NonSignalingPolicy d)
    {c : SenderMark d → Signal d} (hc : Measurable c) :
    Integrable (affineEffort t a) (law σ p c) := by
  have h := law_memLp_source σ p hc
  exact (((h.const_smul a).sub h).integrable_norm_pow (by decide)).const_mul t

private theorem affineEffort_tail_eq (σ t a h : ℝ) (p : NonSignalingPolicy d) :
    (∫ s in (retained a h)ᶜ, affineEffort t a s ∂actualLaw σ p) =
      ∫ s in (retained a h)ᶜ, affineEffort t a s ∂law σ p (shiftedAction a (clippedShift a h)) := by
  let D : Set (SenderMark d) := {m | h < ‖m.2 - a • m.1‖}
  let f : SenderMark d → ℝ := D.indicator (fun m => t * ‖a • m.1 - m.1‖ ^ 2)
  have hD : MeasurableSet D := measurableSet_lt measurable_const (by fun_prop)
  have hf : Measurable f := (show Measurable (fun m : SenderMark d => t * ‖a • m.1 - m.1‖ ^ 2)
    by fun_prop).indicator hD
  have he (s : Transcript d) : (retained a h)ᶜ.indicator (affineEffort t a) s = f (senderMark s) := by
    have hs : s ∈ (retained a h)ᶜ ↔ senderMark s ∈ D := by simp [retained, D, senderMark]
    by_cases hm : s ∈ (retained a h)ᶜ
    · rw [indicator_of_mem hm, show f (senderMark s) = _ from indicator_of_mem (hs.mp hm) _]
      rfl
    · rw [indicator_of_notMem hm, show f (senderMark s) = 0 from indicator_of_notMem (mt hs.mpr hm) _]
  have hA := (measurableSet_retained (d := d) a h).compl
  rw [← law_actual σ p, ← integral_indicator hA, ← integral_indicator hA]
  simp_rw [he]
  rw [← integral_map measurable_senderMark.aemeasurable hf.aestronglyMeasurable,
    ← integral_map measurable_senderMark.aemeasurable hf.aestronglyMeasurable,
    law_map_senderMark σ p measurable_snd,
    law_map_senderMark σ p (measurable_shiftedAction a (measurable_clippedShift a h))]

/-- The additional physical cost on the discarded event relative to the
affine sender effort on the same event. -/
noncomputable def actualTailIncrement (t a : ℝ) (s : Transcript d) : ℝ :=
  let δ := s.2.1 - a • s.1.1
  t * (‖δ‖ ^ 2 + 2 * (a - 1) * ⟪s.1.1, δ⟫_ℝ) + ‖s.2.1 - s.2.2‖ ^ 2

private theorem actualTailIncrement_eq (t a : ℝ) (s : Transcript d) :
    sampleCost t Prod.snd s - affineEffort t a s = actualTailIncrement t a s := by
  have he : s.2.1 - s.1.1 = (a • s.1.1 - s.1.1) + (s.2.1 - a • s.1.1) := by abel
  unfold sampleCost affineEffort actualTailIncrement
  simp only [senderMark]
  rw [he, norm_add_sq_real, inner_sub_left, real_inner_smul_left]
  ring

/-- The signed correction remaining on the discarded event after canceling
the comparison receiver square and the common affine effort. -/
noncomputable def discardedCorrection (a β : ℝ) (s : Transcript d) : ℝ :=
  2 * ⟪zeroResidual a β s, receiverOffset β s⟫_ℝ - ‖zeroResidual a β s‖ ^ 2

private theorem discardedCorrection_eq (t a β h : ℝ) {s : Transcript d} (hs : s ∉ retained a h) :
    ‖receiverOffset β s‖ ^ 2 - (sampleCost t (shiftedAction a (clippedShift a h)) s -
      affineEffort t a s) = discardedCorrection a β s := by
  have hc : ¬ ‖s.2.1 - a • s.1.1‖ ≤ h := hs
  have he : shiftedAction a (clippedShift a h) (senderMark s) = a • s.1.1 := by
    simp [shiftedAction, affineAction, clippedShift, senderMark, hc]
  have hr : a • s.1.1 - s.2.2 = zeroResidual a β s - receiverOffset β s := by
    unfold zeroResidual receiverOffset
    abel
  unfold sampleCost affineEffort discardedCorrection
  rw [he, hr, norm_sub_sq_real (zeroResidual a β s) (receiverOffset β s)]
  ring

set_option maxHeartbeats 900000 in
/-- Finite-parameter physical cost bound corresponding to the clipping step.
The remainder is the explicit Gaussian source-tail integral. -/
theorem policyCost_clipped_lower (σ t a β h ε : ℝ) (p : NonSignalingPolicy d)
    (hβ : β = gain (a * σ)) (hstat : t * (a - 1) + (1 - β) ^ 2 * a = 0)
    (ht : 0 ≤ t) (hh : 0 ≤ h) (hε : 0 < ε) (hmom : FiniteActionMoments σ p)
    (hr : MemLp (receiverOffset β) 2 (law σ p (shiftedAction a (clippedShift a h))))
    (hr₀ : MemLp (receiverOffset β) 2 (law σ p (affineAction a))) :
    (t / 2) * (∫ m, ‖clippedShift a h m‖ ^ 2 ∂senderLaw σ p) +
      (1 - ε) * (∫ s in retained a h, ‖centeredOffset β (clippedShift a h) s‖ ^ 2
        ∂law σ p (shiftedAction a (clippedShift a h))) +
      (∫ s in (retained a h)ᶜ, actualTailIncrement t a s ∂actualLaw σ p) +
      (∫ s in (retained a h)ᶜ, discardedCorrection a β s ∂law σ p (shiftedAction a (clippedShift a h))) -
      sourceTailCost d σ t a β h ε ≤
        (policyCost σ t p).toReal - (policyCost σ t (affinePolicy d a β).toNonSignaling).toReal := by
  let c := shiftedAction a (clippedShift (d := d) a h)
  let μ := law σ p c
  let ν := actualLaw σ p
  let D := (retained (d := d) a h)ᶜ
  have hD : MeasurableSet D := (measurableSet_retained a h).compl
  have hactual := integrable_actualCost σ t p hmom
  have hcomp := integrable_comparisonCost σ t a β h p hh hr
  have haff₀ : Integrable (affineEffort t a) ν := by
    unfold ν
    rw [← law_actual σ p]
    exact affineEffort_integrable σ t a p measurable_snd
  have haff := affineEffort_integrable σ t a p (measurable_shiftedAction a (measurable_clippedShift a h))
  have hrsq : Integrable (fun s => ‖receiverOffset β s‖ ^ 2) μ := hr.integrable_norm_pow (by decide)
  have he₀ : (∫ s in D, actualTailIncrement t a s ∂ν) =
      (∫ s in D, sampleCost t Prod.snd s ∂ν) - (∫ s in D, affineEffort t a s ∂ν) := by
    simp_rw [← actualTailIncrement_eq]
    exact integral_sub hactual.restrict haff₀.restrict
  have he₁ : (∫ s in D, discardedCorrection a β s ∂μ) =
      (∫ s in D, ‖receiverOffset β s‖ ^ 2 ∂μ) - (∫ s in D, sampleCost t c s ∂μ) +
        (∫ s in D, affineEffort t a s ∂μ) := by
    calc
      _ = ∫ s in D, (‖receiverOffset β s‖ ^ 2 - (sampleCost t c s - affineEffort t a s)) ∂μ := by
        exact setIntegral_congr_fun hD fun s hs => (discardedCorrection_eq t a β h hs).symm
      _ = _ := by
        have ht : Integrable (fun s => sampleCost t c s - affineEffort t a s) (μ.restrict D) :=
          (hcomp.sub haff).restrict
        have hs : Integrable (sampleCost t c) (μ.restrict D) := hcomp.restrict
        have he : Integrable (affineEffort t a) (μ.restrict D) := haff.restrict
        rw [integral_sub (hrsq.restrict (s := D)) ht, integral_sub hs he]
        ring
  rw [← actual_integral_sampleCost_eq_policyCost σ t p ht hmom, ← referenceCost_eq_policyCost d σ t a β ht,
    actual_cost_eq_comparison_add_tail σ t a h p hactual hcomp]
  change _ + (∫ s in D, actualTailIncrement t a s ∂ν) + (∫ s in D, discardedCorrection a β s ∂μ) - _ ≤
    comparisonCost σ t a p (clippedShift a h) + (∫ s in D, sampleCost t Prod.snd s ∂ν) -
      (∫ s in D, sampleCost t c s ∂μ) - referenceCost d σ t a β
  rw [he₀, he₁, affineEffort_tail_eq σ t a h p]
  linarith only [comparisonCost_young_sourceTail σ t a β h ε p hβ hstat ht hh hε hr hr₀]

#print axioms actual_integral_sampleCost_eq_policyCost
#print axioms policyCost_clipped_lower

end Journal.ComparisonBound
