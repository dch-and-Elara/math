import Receiver.BornPolicy

namespace Journal.Receiver

open Journal.Gaussian MeasureTheory ProbabilityTheory Set Matrix
open scoped BigOperators ENNReal Matrix.Norms.Elementwise

set_option maxRecDepth 4096

private theorem born_sum_expand (A B : Outcome → Q) :
    ((∑ u, A u) * ∑ v, B v).trace.re = ∑ u, ∑ v, (A u * B v).trace.re := by
  rw [Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro u _
  rw [Finset.mul_sum, Matrix.trace_sum, Complex.re_sum]

/-- The Born kernel on physical actions is the pushforward of the finite labelled
Born law. Coincident actions are combined by the measure sum. -/
theorem joint_atoms {d : ℕ} (sender : Sender d) (offers : OfferSchedule (Signal d))
    (receiver : LocalActions d) (x y : Signal d) :
    (policy sender offers receiver).joint (x, y) =
      ∑ u : Outcome, ∑ v : Outcome,
        ENNReal.ofReal (bornWeight (sender.mode x) (offers.labels y) u v) •
          Measure.dirac (sender.action u x, receiver.action v y) := by
  classical
  apply Measure.ext_prod
  intro A B hA hB
  rw [(policy sender offers receiver).born_rectangle x y A B hA hB,
    alice_eval sender offers receiver x hA, bob_eval sender offers receiver y hB, born_sum_expand]
  have hnonneg (u v : Outcome) :
      0 ≤ (A.indicator (fun _ => aliceState (sender.mode x) u) (sender.action u x) *
        B.indicator (fun _ => bobEffect (offers.labels y) v) (receiver.action v y)).trace.re := by
    by_cases hu : sender.action u x ∈ A <;> by_cases hv : receiver.action v y ∈ B
    · simpa [hu, hv, bornWeight] using bornWeight_nonneg (offers.orthogonal y) (sender.mode x) u v
    all_goals simp [hu, hv]
  rw [ENNReal.ofReal_sum_of_nonneg (fun u _ => Finset.sum_nonneg (fun v _ => hnonneg u v))]
  simp only [_root_.sum_apply]
  apply Finset.sum_congr rfl
  intro u _
  rw [ENNReal.ofReal_sum_of_nonneg (fun v _ => hnonneg u v)]
  apply Finset.sum_congr rfl
  intro v _
  rw [_root_.smul_apply, Measure.dirac_apply' _ (hA.prod hB)]
  by_cases hu : sender.action u x ∈ A <;> by_cases hv : receiver.action v y ∈ B <;>
    simp [hu, hv, bornWeight, smul_eq_mul]

/-- Evaluate the physical, likelihood-weighted law by its finite labelled Born
probabilities, with the likelihood taken at the actual sender action. -/
theorem actualLaw_lintegral {d : ℕ} (σ : ℝ) (sender : Sender d)
    (offers : OfferSchedule (Signal d)) (receiver : LocalActions d)
    {f : Transcript d → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ z, f z ∂Journal.Gaussian.actualLaw σ (policy sender offers receiver).toNonSignaling) =
      ∫⁻ x, ∫⁻ y, ∑ u : Outcome, ∑ v : Outcome,
        ENNReal.ofReal (bornWeight (sender.mode x) (offers.labels y) u v) *
          (noiseLikelihood (y - sender.action u x) *
            f ((x, y), (sender.action u x, receiver.action v y))) ∂volume ∂sourceLaw d σ := by
  let l : Transcript d → ℝ≥0∞ := fun z => noiseLikelihood (z.1.2 - z.2.1)
  have hl : Measurable l := (noiseLikelihood_measurable d).comp (by fun_prop)
  unfold Journal.Gaussian.actualLaw
  rw [lintegral_withDensity_eq_lintegral_mul _ hl hf,
    Measure.lintegral_compProd (hl.mul hf),
    lintegral_prod _ (((hl.mul hf).lintegral_kernel_prod_right'
      (κ := (policy sender offers receiver).toNonSignaling.joint)).aemeasurable)]
  refine lintegral_congr (fun x => lintegral_congr (fun y => ?_))
  change (∫⁻ uv, l ((x, y), uv) * f ((x, y), uv) ∂(policy sender offers receiver).joint (x, y)) = _
  rw [joint_atoms]
  simp only [lintegral_finsetSum_measure, lintegral_smul_measure, lintegral_dirac, smul_eq_mul]
  rfl

#print axioms joint_atoms
#print axioms actualLaw_lintegral

end Journal.Receiver
