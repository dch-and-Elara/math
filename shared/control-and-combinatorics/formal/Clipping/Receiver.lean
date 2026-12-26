import Clipping.Projection
import Clipping.ReceiverMap
import Comparison.Cost
import Gaussian.QuantumValueFinite

set_option maxHeartbeats 300000
set_option maxRecDepth 4096

namespace Journal.Gaussian

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

/-- Clip the receiver action about its own observation. -/
noncomputable def NonSignalingPolicy.clipReceiver {d : ℕ}
    (p : NonSignalingPolicy d) (B : ℝ) : NonSignalingPolicy d :=
  p.mapReceiver (fun z => receiverClip B z.1 z.2) (measurable_receiverClip B)

theorem NonSignalingPolicy.clipReceiver_joint {d : ℕ} (p : NonSignalingPolicy d)
    (B : ℝ) (x y : Signal d) :
    (p.clipReceiver B).joint (x, y) =
      (p.joint (x, y)).map (fun uv => (uv.1, receiverClip B y uv.2)) :=
  p.mapReceiver_joint (measurable_receiverClip B) (x, y)

private theorem bound_after_map {d : ℕ} (μ : Measure (Signal d × Signal d))
    (f : Signal d × Signal d → Signal d) (hf : Measurable f) (y : Signal d) (B : ℝ)
    (h : ∀ v, ‖f (y,v) - y‖ ≤ B) :
    ∀ᵐ uv ∂μ.map (fun z => (z.1, f (y,z.2))), ‖uv.2 - y‖ ≤ B := by
  have hl : Measurable (fun v => f (y,v)) := hf.comp (measurable_prodMk_left (x := y))
  have hu : Measurable (fun z : Signal d × Signal d => (z.1, f (y,z.2))) :=
    measurable_fst.prodMk (hl.comp measurable_snd)
  rw [ae_map_iff hu.aemeasurable (measurableSet_le (by fun_prop) measurable_const)]
  exact ae_of_all _ (fun z => h z.2)

theorem NonSignalingPolicy.clipReceiver_joint_ae_bound {d : ℕ} (p : NonSignalingPolicy d)
    {B : ℝ} (hB : 0 ≤ B) (x y : Signal d) :
    ∀ᵐ uv ∂(p.clipReceiver B).joint (x, y), ‖uv.2 - y‖ ≤ B := by
  rw [p.clipReceiver_joint B x y]
  exact bound_after_map (p.joint (x,y)) (fun z => receiverClip B z.1 z.2)
    (measurable_receiverClip B) y B (receiverClip_norm_offset_le hB y)

/-- The offset second moment is bounded by the squared radius at every
pair of inputs, even when the old conditional moment is infinite. -/
theorem NonSignalingPolicy.clipReceiver_joint_offset_secondMoment_le {d : ℕ}
    (p : NonSignalingPolicy d) {B : ℝ} (hB : 0 ≤ B) (x y : Signal d) :
    (∫⁻ uv, ENNReal.ofReal (‖uv.2 - y‖ ^ 2) ∂(p.clipReceiver B).joint (x, y)) ≤
      ENNReal.ofReal (B ^ 2) := by
  have h : (∫⁻ uv, ENNReal.ofReal (‖uv.2 - y‖ ^ 2) ∂(p.clipReceiver B).joint (x, y)) ≤
      ∫⁻ _uv, ENNReal.ofReal (B ^ 2) ∂(p.clipReceiver B).joint (x, y) :=
    lintegral_mono_ae ((p.clipReceiver_joint_ae_bound hB x y).mono fun uv hv =>
      ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) hv 2))
  simpa only [lintegral_const, measure_univ, mul_one] using h

theorem actualLaw_clipReceiver {d : ℕ} (σ : ℝ) (p : NonSignalingPolicy d) (B : ℝ) :
    actualLaw σ (p.clipReceiver B) =
      (actualLaw σ p).map (mapReceiverTranscript (fun z => receiverClip B z.1 z.2)) :=
  actualLaw_mapReceiver σ p (measurable_receiverClip B)

/-- The part of the standard Gaussian noise second moment outside the
radius cutoff. This depends on the physical noise alone. -/
noncomputable def noiseTailSecondMoment {d : ℕ} (B : ℝ) : ℝ≥0∞ :=
  ∫⁻ n : Signal d, (if B < ‖n‖ then ENNReal.ofReal (‖n‖ ^ 2) else 0) ∂sourceLaw d 1

private noncomputable def tailNormSq {d : ℕ} (B : ℝ) (n : Signal d) : ℝ≥0∞ :=
  if B < ‖n‖ then ENNReal.ofReal (‖n‖ ^ 2) else 0

private theorem measurable_tailNormSq {d : ℕ} (B : ℝ) :
    Measurable (tailNormSq (d := d) B) := by
  unfold tailNormSq
  exact Measurable.ite (measurableSet_lt measurable_const measurable_norm)
    (by fun_prop) measurable_const

theorem noiseTailSecondMoment_lt_top (d : ℕ) (B : ℝ) :
    noiseTailSecondMoment (d := d) B < ⊤ := by
  unfold noiseTailSecondMoment
  refine lt_of_le_of_lt ?_ (source_secondMoment_finite d 1)
  apply lintegral_mono
  intro n
  dsimp only
  split_ifs <;> simp

theorem actualLaw_noiseTailSecondMoment {d : ℕ} (σ : ℝ) (B : ℝ) (p : NonSignalingPolicy d) :
    (∫⁻ s, (if B < ‖s.1.2 - s.2.1‖ then ENNReal.ofReal (‖s.1.2 - s.2.1‖ ^ 2) else 0)
      ∂actualLaw σ p) = noiseTailSecondMoment (d := d) B := by
  change (∫⁻ s, tailNormSq B (Comparison.noise Prod.snd s) ∂actualLaw σ p) = _
  rw [← Comparison.law_actual σ p, ← lintegral_map (measurable_tailNormSq B)
    (Comparison.measurable_noise measurable_snd), Comparison.law_map_noise σ p measurable_snd]
  rfl

private theorem receiverClip_error_ofReal_le {d : ℕ} {B : ℝ} (hB : 0 ≤ B) (u y v : Signal d) :
    ENNReal.ofReal (‖u - receiverClip B y v‖ ^ 2) ≤
      ENNReal.ofReal (‖u - v‖ ^ 2) + 4 * tailNormSq B (y - u) := by
  by_cases h : B < ‖y - u‖
  · calc
      _ ≤ ENNReal.ofReal (4 * ‖y - u‖ ^ 2) :=
        ENNReal.ofReal_le_ofReal (receiverClip_error_sq_le_of_outside hB u y v h)
      _ = 4 * tailNormSq B (y - u) := by
        rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, tailNormSq, ite_eq_left h]
      _ ≤ _ := le_add_self
  · have hu : ‖u - y‖ ≤ B := by simpa only [norm_sub_rev] using le_of_not_gt h
    simpa [tailNormSq, h] using
      ENNReal.ofReal_le_ofReal (receiverClip_error_sq_le_of_inside hB u y v hu)

/-- The original physical Gaussian cost increases by at most four times
the pure-noise tail second moment. No action-moment assumption is needed
for the inequality in extended nonnegative reals. -/
theorem policyCost_clipReceiver_le {d : ℕ} (σ t : ℝ) (p : NonSignalingPolicy d)
    {B : ℝ} (hB : 0 ≤ B) :
    policyCost σ t (p.clipReceiver B) ≤ policyCost σ t p + 4 * noiseTailSecondMoment (d := d) B := by
  let F (s : Transcript d) := ENNReal.ofReal t * ENNReal.ofReal (‖s.2.1 - s.1.1‖ ^ 2) +
    ENNReal.ofReal (‖s.2.1 - s.2.2‖ ^ 2)
  have hF : Measurable F := by dsimp only [F]; fun_prop
  let T (s : Transcript d) := tailNormSq B (s.1.2 - s.2.1)
  have hT : Measurable T := (measurable_tailNormSq B).comp (by fun_prop)
  change (∫⁻ s, F s ∂actualLaw σ (p.clipReceiver B)) ≤ _
  rw [actualLaw_clipReceiver, lintegral_map hF
    (measurable_mapReceiverTranscript (measurable_receiverClip B))]
  calc
    _ ≤ ∫⁻ s, F s + 4 * T s ∂actualLaw σ p := by
      apply lintegral_mono
      intro s
      change ENNReal.ofReal t * ENNReal.ofReal (‖s.2.1 - s.1.1‖ ^ 2) +
        ENNReal.ofReal (‖s.2.1 - receiverClip B s.1.2 s.2.2‖ ^ 2) ≤ F s + 4 * T s
      exact (add_le_add_right (receiverClip_error_ofReal_le hB s.2.1 s.1.2 s.2.2) _).trans_eq
        (add_assoc _ _ _).symm
    _ = _ := by
      rw [lintegral_add_left hF, lintegral_const_mul _ hT]
      change policyCost σ t p + 4 * (∫⁻ s, tailNormSq B (s.1.2 - s.2.1) ∂actualLaw σ p) = _
      exact congrArg (fun r : ℝ≥0∞ => policyCost σ t p + 4 * r)
        (actualLaw_noiseTailSecondMoment σ B p)

end Journal.Gaussian

namespace Journal.Comparison

open Journal.Gaussian MeasureTheory Set
open scoped ENNReal

private theorem transcript_map_bound {d : ℕ} (μ : Measure (Transcript d))
    (f : Signal d × Signal d → Signal d) (hf : Measurable f) (B : ℝ)
    (h : ∀ y v, ‖f (y,v) - y‖ ≤ B) :
    ∀ᵐ s ∂μ.map (mapReceiverTranscript f), ‖s.2.2 - s.1.2‖ ≤ B := by
  rw [ae_map_iff (measurable_mapReceiverTranscript hf).aemeasurable
    (measurableSet_le (by fun_prop) measurable_const)]
  exact ae_of_all _ (fun s => h s.1.2 s.2.2)

theorem law_ae_clipReceiver_bound {d : ℕ} (σ : ℝ) (p : NonSignalingPolicy d)
    {B : ℝ} (hB : 0 ≤ B) {c : SenderMark d → Signal d} (hc : Measurable c) :
    ∀ᵐ s ∂law σ (p.clipReceiver B) c, ‖s.2.2 - s.1.2‖ ≤ B := by
  unfold NonSignalingPolicy.clipReceiver
  rw [law_mapReceiver σ p (measurable_receiverClip B) hc]
  exact transcript_map_bound (law σ p c) (fun z => receiverClip B z.1 z.2)
    (measurable_receiverClip B) B (receiverClip_norm_offset_le hB)

/-- The clipped receiver satisfies the offset moment required by the
comparison-cost expansion, for every permitted sender-action map. -/
theorem law_memLp_receiverOffset_clipReceiver {d : ℕ} (σ b : ℝ) (p : NonSignalingPolicy d)
    {B : ℝ} (hB : 0 ≤ B) {c : SenderMark d → Signal d} (hc : Measurable c)
    (hc₂ : MemLp c 2 (senderLaw σ p)) :
    MemLp (receiverOffset b) 2 (law σ (p.clipReceiver B) c) := by
  have hc₂' : MemLp c 2 (senderLaw σ (p.clipReceiver B)) := by
    change MemLp c 2 (senderLaw σ (p.mapReceiver _ (measurable_receiverClip B)))
    rw [senderLaw_mapReceiver σ p (measurable_receiverClip B)]
    exact hc₂
  exact law_memLp_receiverOffset_of_observation_bound σ b B (p.clipReceiver B) hc hc₂'
    (law_ae_clipReceiver_bound σ p hB hc)

end Journal.Comparison

namespace Journal.Gaussian

open MeasureTheory
open scoped ENNReal

private theorem moments_of_sender_and_bound {d : ℕ} (σ : ℝ) (q : NonSignalingPolicy d)
    (B : ℝ) (hU : MemLp (Prod.snd : Comparison.SenderMark d → Signal d) 2 (Comparison.senderLaw σ q))
    (hb : ∀ᵐ s ∂Comparison.law σ q Prod.snd, ‖s.2.2 - s.1.2‖ ≤ B) :
    FiniteActionMoments σ q := by
  have hu := Comparison.law_memLp_sender σ q (c := Prod.snd) measurable_snd hU
  have hv := Comparison.law_memLp_receiverOffset_of_observation_bound σ 0 B q
    (c := Prod.snd) measurable_snd hU hb
  have hv' : MemLp (fun s : Transcript d => s.2.2) 2 (Comparison.law σ q Prod.snd) := by
    have hf : (Comparison.receiverOffset (d := d) 0) = (fun s : Transcript d => s.2.2) := by
      funext s
      simp [Comparison.receiverOffset]
    rw [hf] at hv
    exact hv
  have hi : Integrable (fun s : Transcript d => ‖s.2.1‖^2 + ‖s.2.2‖^2)
      (Comparison.law σ q Prod.snd) :=
    (hu.integrable_norm_pow (by decide)).add (hv'.integrable_norm_pow (by decide))
  rw [Comparison.law_actual] at hi
  unfold FiniteActionMoments
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun s => add_nonneg (sq_nonneg _) (sq_nonneg _))]
  exact ENNReal.ofReal_lt_top

theorem finiteActionMoments_clipReceiver_of_sender {d : ℕ} (σ : ℝ) (p : NonSignalingPolicy d)
    {B : ℝ} (hB : 0 ≤ B)
    (hU : MemLp (Prod.snd : Comparison.SenderMark d → Signal d) 2 (Comparison.senderLaw σ p)) :
    FiniteActionMoments σ (p.clipReceiver B) := by
  apply moments_of_sender_and_bound σ (p.clipReceiver B) B _ (Comparison.law_ae_clipReceiver_bound σ p hB measurable_snd)
  unfold NonSignalingPolicy.clipReceiver
  rwa [Comparison.senderLaw_mapReceiver σ p (measurable_receiverClip B)]

theorem finiteActionMoments_clipReceiver {d : ℕ} (σ : ℝ) (p : NonSignalingPolicy d)
    {B : ℝ} (hB : 0 ≤ B) (hp : FiniteActionMoments σ p) :
    FiniteActionMoments σ (p.clipReceiver B) := by
  apply finiteActionMoments_clipReceiver_of_sender σ p hB
  have hm : Measurable (fun s : Transcript d => s.2.1) := by fun_prop
  have hfin : (∫⁻ s, ENNReal.ofReal (‖s.2.1‖ ^ 2) ∂actualLaw σ p) < ⊤ :=
    (lintegral_mono fun s => ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (sq_nonneg _))).trans_lt hp
  have hi : Integrable (fun s : Transcript d => ‖s.2.1‖ ^ 2) (actualLaw σ p) :=
    (lintegral_ofReal_ne_top_iff_integrable (by fun_prop) (ae_of_all _ fun _ => sq_nonneg _)).1 hfin.ne
  have hu : MemLp (fun s : Transcript d => s.2.1) 2 (actualLaw σ p) :=
    (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).2 hi
  rw [← Comparison.law_map_senderMark σ p (measurable_snd (α := Signal d) (β := Signal d))]
  exact (memLp_map_measure_iff measurable_snd.aestronglyMeasurable
    Comparison.measurable_senderMark.aemeasurable).2 hu

#print axioms NonSignalingPolicy.clipReceiver_joint_ae_bound
#print axioms NonSignalingPolicy.clipReceiver_joint_offset_secondMoment_le
#print axioms actualLaw_clipReceiver
#print axioms actualLaw_noiseTailSecondMoment
#print axioms noiseTailSecondMoment_lt_top
#print axioms policyCost_clipReceiver_le
#print axioms Comparison.law_memLp_receiverOffset_clipReceiver
#print axioms finiteActionMoments_clipReceiver_of_sender
#print axioms finiteActionMoments_clipReceiver

end Journal.Gaussian
