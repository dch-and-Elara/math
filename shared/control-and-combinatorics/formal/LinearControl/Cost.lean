import LinearControl.Physical
import LinearControl.Moments
import Mathlib.Tactic.Abel

namespace Journal.LinearControl

open Journal.Gaussian MeasureTheory
open scoped ENNReal

private abbrev COp (d : ℕ) := Signal d →L[ℝ] Signal d

/-- The two independent Gaussian inputs contribute separate squared operator
norms, in addition to the squared translation. -/
theorem lintegral_two_gaussian_affine_sq {d : ℕ} (σ : ℝ)
    (A B : COp d) (c : Signal d) :
    (∫⁻ x, ∫⁻ n, ENNReal.ofReal (‖A x + B n + c‖ ^ 2)
      ∂sourceLaw d 1 ∂sourceLaw d σ) =
      ENNReal.ofReal (σ ^ 2 * hsSq A.toLinearMap + hsSq B.toLinearMap + ‖c‖ ^ 2) := by
  have hb : 0 ≤ hsSq B.toLinearMap := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have ha : 0 ≤ hsSq A.toLinearMap := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hinner (x : Signal d) :
      (∫⁻ n, ENNReal.ofReal (‖A x + B n + c‖ ^ 2) ∂sourceLaw d 1) =
        ENNReal.ofReal (hsSq B.toLinearMap) + ENNReal.ofReal (‖A x + c‖ ^ 2) := by
    have he (n : Signal d) : A x + B n + c = B n + (A x + c) := by abel
    simp_rw [he]
    rw [lintegral_source_affine_sq, one_pow, one_mul, ENNReal.ofReal_add hb (sq_nonneg _)]
  simp_rw [hinner]
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
    lintegral_source_affine_sq,
    ← ENNReal.ofReal_add hb (add_nonneg (mul_nonneg (sq_nonneg _) ha) (sq_nonneg _))]
  congr 1
  ring

private theorem affine_transcript_sq {d : ℕ} (σ : ℝ) (p : AffinePolicy d)
    (f : Transcript d → Signal d) (hf : Measurable f) (A B : COp d) (c : Signal d)
    (he : ∀ x n, f ((x, n + p.toDeterministic.sender x),
      (p.toDeterministic.sender x, p.toDeterministic.receiver (n + p.toDeterministic.sender x))) =
        A x + B n + c) :
    (∫⁻ z, ENNReal.ofReal (‖f z‖ ^ 2) ∂actualLaw σ p.toDeterministic.toNonSignaling) =
      ENNReal.ofReal (σ ^ 2 * hsSq A.toLinearMap + hsSq B.toLinearMap + ‖c‖ ^ 2) := by
  rw [deterministic_noise_lintegral p.toDeterministic σ (by fun_prop)]
  simp only [he]
  exact lintegral_two_gaussian_affine_sq σ A B c

@[simp] theorem hsSq_zero (d : ℕ) : hsSq (0 : Op d) = 0 := by simp [hsSq]

@[simp] theorem hsSq_neg {d : ℕ} (A : Op d) : hsSq (-A) = hsSq A := by simp [hsSq]

theorem affinePolicy_finiteActionMoments {d : ℕ} (σ : ℝ) (p : AffinePolicy d) :
    FiniteActionMoments σ p.toDeterministic.toNonSignaling := by
  have hu := affine_transcript_sq σ p (fun z => z.2.1) (by fun_prop)
    p.senderLinear 0 p.senderConstant (by intro x n; simp [AffinePolicy.toDeterministic])
  have hv := affine_transcript_sq σ p (fun z => z.2.2) (by fun_prop)
    (p.receiverLinear.comp p.senderLinear) p.receiverLinear
    (p.receiverLinear p.senderConstant + p.receiverConstant) (by
      intro x n
      simp only [AffinePolicy.toDeterministic, map_add, ContinuousLinearMap.comp_apply]
      abel)
  unfold FiniteActionMoments
  simp_rw [ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
  rw [lintegral_add_left (by fun_prop), hu, hv]
  exact ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩

/-- Real quadratic expansion of the physical cost of an arbitrary affine policy. -/
noncomputable def affineRealCost {d : ℕ} (σ t : ℝ) (p : AffinePolicy d) : ℝ :=
  let A := p.senderLinear.toLinearMap
  let B := p.receiverLinear.toLinearMap
  t * (σ ^ 2 * hsSq (A - LinearMap.id) + ‖p.senderConstant‖ ^ 2) +
    (σ ^ 2 * hsSq ((LinearMap.id - B).comp A) + hsSq B +
      ‖p.senderConstant - p.receiverLinear p.senderConstant - p.receiverConstant‖ ^ 2)

theorem affinePolicy_cost {d : ℕ} (σ t : ℝ) (ht : 0 ≤ t) (p : AffinePolicy d) :
    policyCost σ t p.toDeterministic.toNonSignaling = ENNReal.ofReal (affineRealCost σ t p) := by
  let Id : COp d := ContinuousLinearMap.id ℝ (Signal d)
  have he := affine_transcript_sq σ p (fun z => z.2.1 - z.1.1) (by fun_prop)
    (p.senderLinear - Id) 0 p.senderConstant (by
      intro x n
      change p.senderLinear x + p.senderConstant - x =
        (p.senderLinear x - x) + 0 + p.senderConstant
      abel)
  have hr := affine_transcript_sq σ p (fun z => z.2.1 - z.2.2) (by fun_prop)
    ((Id - p.receiverLinear).comp p.senderLinear) (-p.receiverLinear)
    (p.senderConstant - p.receiverLinear p.senderConstant - p.receiverConstant) (by
      intro x n
      change p.senderLinear x + p.senderConstant -
        (p.receiverLinear (n + (p.senderLinear x + p.senderConstant)) + p.receiverConstant) =
        (p.senderLinear x - p.receiverLinear (p.senderLinear x)) + -p.receiverLinear n +
          (p.senderConstant - p.receiverLinear p.senderConstant - p.receiverConstant)
      simp only [map_add]
      abel)
  unfold policyCost affineRealCost
  rw [lintegral_add_left (by fun_prop), lintegral_const_mul _ (by fun_prop), he, hr]
  simp only [ContinuousLinearMap.toLinearMap_zero, hsSq_zero, add_zero,
    ContinuousLinearMap.toLinearMap_sub, ContinuousLinearMap.coe_id,
    ContinuousLinearMap.toLinearMap_comp, ContinuousLinearMap.toLinearMap_neg, hsSq_neg, Id]
  rw [← ENNReal.ofReal_mul ht, ← ENNReal.ofReal_add]
  all_goals
    unfold hsSq
    positivity

#print axioms Journal.LinearControl.affinePolicy_finiteActionMoments
#print axioms Journal.LinearControl.affinePolicy_cost

end Journal.LinearControl
