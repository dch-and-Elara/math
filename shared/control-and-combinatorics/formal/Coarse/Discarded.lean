import Comparison.Cost

namespace Journal.Coarse

open Journal.Gaussian Journal.Comparison MeasureTheory Set
open scoped ENNReal InnerProductSpace

variable {d : ℕ}

def discarded (d : ℕ) (a h : ℝ) : Set (Transcript d) := (retained a h)ᶜ

def discardedMark (d : ℕ) (a h : ℝ) : Set (SenderMark d) := {m | h < ‖m.2 - a • m.1‖}

@[measurability] theorem measurableSet_discarded (a h : ℝ) : MeasurableSet (discarded d a h) :=
  (measurableSet_retained a h).compl

@[measurability] theorem measurableSet_discardedMark (a h : ℝ) : MeasurableSet (discardedMark d a h) :=
  measurableSet_lt measurable_const (by fun_prop)

theorem mem_discarded_iff (a h : ℝ) (s : Transcript d) : s ∈ discarded d a h ↔
    h < ‖s.2.1 - a • s.1.1‖ := by simp [discarded, retained]

theorem discarded_eq_preimage (a h : ℝ) : discarded d a h = senderMark ⁻¹' discardedMark d a h := by
  ext s
  rw [mem_discarded_iff]
  rfl

noncomputable def clippedLaw (σ a h : ℝ) (p : NonSignalingPolicy d) : Measure (Transcript d) :=
  law σ p (shiftedAction a (clippedShift a h))

def displacement (a : ℝ) (s : Transcript d) : Signal d := s.2.1 - a • s.1.1

noncomputable def tailEffort (t a : ℝ) (s : Transcript d) : ℝ :=
  t * (‖displacement a s‖ ^ 2 + 2 * (a - 1) * ⟪s.1.1, displacement a s⟫_ℝ)

/-- Retain three quarters of the discarded effort at a cost of four times
the discarded source second moment. -/
theorem tailEffort_pointwise (t a : ℝ) (ht : 0 ≤ t) (ha : |a - 1| ≤ 1) (s : Transcript d) :
    (3 * t / 4) * ‖displacement a s‖ ^ 2 - 4 * t * ‖s.1.1‖ ^ 2 ≤ tailEffort t a s := by
  let v := displacement a s
  let x := s.1.1
  have hi : -(‖x‖ * ‖v‖) ≤ (a - 1) * ⟪x, v⟫_ℝ := by
    have h : |(a - 1) * ⟪x, v⟫_ℝ| ≤ ‖x‖ * ‖v‖ := by
      rw [abs_mul]
      exact (mul_le_mul ha (abs_real_inner_le_norm _ _) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    exact (abs_le.mp h).1
  have hs : (3 / 4 : ℝ) * ‖v‖ ^ 2 - 4 * ‖x‖ ^ 2 ≤ ‖v‖ ^ 2 + 2 * ((a - 1) * ⟪x, v⟫_ℝ) := by
    nlinarith only [hi, sq_nonneg (‖v‖ / 2 - 2 * ‖x‖)]
  unfold tailEffort
  dsimp [v, x] at hs
  nlinarith only [mul_le_mul_of_nonneg_left hs ht]

theorem actual_memLp_outputs (σ : ℝ) (p : NonSignalingPolicy d) (hm : FiniteActionMoments σ p) :
    MemLp (fun s => s.2.1) 2 (actualLaw σ p) ∧ MemLp (fun s => s.2.2) 2 (actualLaw σ p) := by
  have h {f : Transcript d → Signal d} (hf : Measurable f)
      (hle : ∀ s, ‖f s‖ ^ 2 ≤ ‖s.2.1‖ ^ 2 + ‖s.2.2‖ ^ 2) : MemLp f 2 (actualLaw σ p) := by
    refine (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).2
      ⟨(hf.norm.pow_const _).aestronglyMeasurable,
        (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => sq_nonneg _)).2 ?_⟩
    exact (lintegral_mono fun s => ENNReal.ofReal_le_ofReal (hle s)).trans_lt hm
  exact ⟨h (by fun_prop) (fun _ => le_add_of_nonneg_right (sq_nonneg _)),
    h (by fun_prop) (fun _ => le_add_of_nonneg_left (sq_nonneg _))⟩

theorem actual_memLp_source (σ : ℝ) (p : NonSignalingPolicy d) :
    MemLp (fun s => s.1.1) 2 (actualLaw σ p) := by
  rw [← law_actual σ p]
  exact law_memLp_source σ p measurable_snd

theorem actual_memLp_displacement (σ a : ℝ) (p : NonSignalingPolicy d) (hm : FiniteActionMoments σ p) :
    MemLp (displacement a) 2 (actualLaw σ p) :=
  (actual_memLp_outputs σ p hm).1.sub ((actual_memLp_source σ p).const_smul a)

theorem tailEffort_integrable (σ t a : ℝ) (p : NonSignalingPolicy d) (hm : FiniteActionMoments σ p) :
    Integrable (tailEffort t a) (actualLaw σ p) := by
  have hV := actual_memLp_displacement σ a p hm
  have hi := integrable_inner_of_memLp (f := fun s : Transcript d => s.1.1) (g := displacement a)
    (by fun_prop) (by unfold displacement; fun_prop) (actual_memLp_source σ p) hV
  exact ((hV.integrable_norm_pow (by decide)).add (hi.const_mul (2 * (a - 1)))).const_mul t

theorem tailEffort_integral_lower (σ t a h : ℝ) (p : NonSignalingPolicy d)
    (ht : 0 ≤ t) (ha : |a - 1| ≤ 1) (hm : FiniteActionMoments σ p) :
    (3 * t / 4) * (∫ s in discarded d a h, ‖displacement a s‖ ^ 2 ∂actualLaw σ p) -
      4 * t * (∫ s in discarded d a h, ‖s.1.1‖ ^ 2 ∂actualLaw σ p) ≤
      ∫ s in discarded d a h, tailEffort t a s ∂actualLaw σ p := by
  have hV : Integrable (fun s => ‖displacement a s‖ ^ 2) (actualLaw σ p) :=
    (actual_memLp_displacement σ a p hm).integrable_norm_pow (by decide)
  have hX : Integrable (fun s => ‖s.1.1‖ ^ 2) (actualLaw σ p) :=
    (actual_memLp_source σ p).integrable_norm_pow (by decide)
  have hi := setIntegral_mono_on ((hV.const_mul (3 * t / 4)).sub (hX.const_mul (4 * t))).restrict
    (tailEffort_integrable σ t a p hm).restrict (measurableSet_discarded a h)
    (fun s _ => tailEffort_pointwise t a ht ha s)
  simp only [Pi.sub_apply] at hi
  rw [integral_sub (hV.const_mul _).restrict (hX.const_mul _).restrict,
    integral_const_mul, integral_const_mul] at hi
  exact hi

noncomputable def noiseSquare (d : ℕ) : ℝ := ∫ n : Signal d, ‖n‖ ^ 2 ∂sourceLaw d 1

theorem noiseSquare_nonneg (d : ℕ) : 0 ≤ noiseSquare d := integral_nonneg (fun _ => sq_nonneg _)

noncomputable def capLinear (d : ℕ) (B : ℝ) : ℝ := 2 * (B + 1 + noiseSquare d)

noncomputable def capConstant (d : ℕ) (B β : ℝ) : ℝ :=
  (2 * β * B) + (2 * β ^ 2 + 2 * β * (B + 1)) * noiseSquare d

noncomputable def receiverEnvelope (B β : ℝ) (u n : Signal d) : ℝ :=
  (2 * ‖u‖ ^ 2 + 2 * (B + 1) * ‖u‖ + 2 * β * B) +
    (2 * ‖u‖ + 2 * β ^ 2 + 2 * β * (B + 1)) * ‖n‖ ^ 2

theorem receiver_correction_pointwise (B β : ℝ) (hB : 0 ≤ B) (hb : 0 ≤ β) (hb' : β ≤ 1)
    (u n W : Signal d) (hW : ‖W‖ ≤ B) :
    let Z := (1 - β) • u - β • n
    |2 * ⟪Z, W + Z + n⟫_ℝ - ‖Z‖ ^ 2| ≤ receiverEnvelope B β u n := by
  let Z := (1 - β) • u - β • n
  let x := ‖u‖
  let y := ‖n‖
  have hx : 0 ≤ x := norm_nonneg _
  have hy : 0 ≤ y := norm_nonneg _
  have hz : ‖Z‖ ≤ x + β * y := by
    refine (norm_sub_le _ _).trans ?_
    simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg hb, abs_of_nonneg (sub_nonneg.mpr hb')]
    change (1 - β) * x + β * y ≤ x + β * y
    nlinarith [mul_nonneg hb hx]
  have he : 2 * ⟪Z, W + Z + n⟫_ℝ - ‖Z‖ ^ 2 =
      (‖Z‖ ^ 2 + 2 * ⟪Z, W⟫_ℝ) + 2 * ⟪Z, n⟫_ℝ := by
    simp only [inner_add_right, real_inner_self_eq_norm_sq]
    ring
  change |2 * ⟪Z, W + Z + n⟫_ℝ - ‖Z‖ ^ 2| ≤ _
  rw [he]
  calc
    _ ≤ ‖Z‖ ^ 2 + 2 * (‖Z‖ * ‖W‖) + 2 * (‖Z‖ * y) := by
      refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans ?_) ?_)
      · rw [abs_of_nonneg (sq_nonneg ‖Z‖), abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _)
          (by norm_num : (0 : ℝ) ≤ 2))
      · rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by norm_num : (0 : ℝ) ≤ 2)
    _ ≤ (x + β * y) ^ 2 + 2 * ((x + β * y) * B) + 2 * ((x + β * y) * y) := by
      gcongr
    _ ≤ receiverEnvelope B β u n := by
      have h₁ : (x + β * y) ^ 2 ≤ 2 * (x ^ 2 + β ^ 2 * y ^ 2) := by
        nlinarith [sq_nonneg (x - β * y)]
      have h₂ : y ≤ 1 + y ^ 2 := by nlinarith [sq_nonneg (y - 1 / 2)]
      have h₃ := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ 2 * (x + β * B) by positivity)
      change _ ≤ (2 * x ^ 2 + 2 * (B + 1) * x + 2 * β * B) +
        (2 * x + 2 * β ^ 2 + 2 * β * (B + 1)) * y ^ 2
      linarith only [h₁, h₃]

#print axioms tailEffort_integral_lower
#print axioms receiver_correction_pointwise

end Journal.Coarse
