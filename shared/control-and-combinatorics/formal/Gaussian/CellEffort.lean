import Gaussian.CellSelection

namespace Journal.Receiver
open Journal.Gaussian Gaussian.Threshold Filter MeasureTheory Set
open scoped ENNReal Topology

set_option maxRecDepth 4096
set_option maxHeartbeats 900000

noncomputable def channelEffort (σ : ℝ) (p : NonSignalingPolicy 4) : ℝ :=
  (∫⁻ s, ENNReal.ofReal (‖s.2.1 - s.1.1‖ ^ 2) ∂actualLaw σ p).toReal

theorem channelEffort_integral (σ : ℝ) (p : Sender 4) (o : OfferSchedule (Signal 4))
    (q : LocalActions 4) (hi : Integrable (expectedEffort p) (sourceLaw 4 σ)) :
    channelEffort σ (policy p o q).toNonSignaling =
      ∫ x, expectedEffort p x ∂sourceLaw 4 σ := by
  let P := (policy p o q).toNonSignaling
  let f : (Signal 4 × Signal 4) × Signal 4 → ℝ≥0∞ :=
    fun s => ENNReal.ofReal (‖s.1.2 - s.1.1‖ ^ 2)
  have hf : Measurable f := by unfold f; fun_prop
  have h := actualLaw_lintegral_sender_noise σ P hf
  have hz (x u : Signal 4) : (∫⁻ n, f ((x,u),n) * noiseLikelihood n) =
      ENNReal.ofReal (‖u - x‖ ^ 2) := by
    change (∫⁻ n : Signal 4, ENNReal.ofReal (‖u-x‖ ^ 2) * noiseLikelihood n) = _
    rw [lintegral_const_mul _ (noiseLikelihood_measurable 4), noiseLikelihood_integrates_to_one,
      mul_one]
  simp_rw [hz] at h
  have hh (x : Signal 4) :
      (∫⁻ u, ENNReal.ofReal (‖u - x‖ ^ 2) ∂P.senderMarginal x) =
        ENNReal.ofReal (expectedEffort p x) := by
    have hm : Measurable (fun u : Signal 4 => ENNReal.ofReal (‖u - x‖ ^ 2)) := by fun_prop
    rw [NonSignalingPolicy.senderMarginal, lintegral_map hm measurable_fst]
    change (∫⁻ uv, ENNReal.ofReal (‖uv.1 - x‖ ^ 2) ∂(policy p o q).joint (x,0)) = _
    rw [joint_atoms, expectedEffort, ENNReal.ofReal_sum_of_nonneg
      (fun _ _ => mul_nonneg (bornRow_nonneg _ _) (sq_nonneg _))]
    simp only [lintegral_finsetSum_measure, lintegral_smul_measure, lintegral_dirac, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro u _
    rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg
      (fun v _ => bornWeight_nonneg (o.orthogonal 0) _ u v), bornWeight_row,
      ENNReal.ofReal_mul (bornRow_nonneg _ _)]
  simp_rw [hh] at h
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (expectedEffort_nonneg p))] at h
  exact (congrArg ENNReal.toReal h).trans (ENNReal.toReal_ofReal
    (integral_nonneg (expectedEffort_nonneg p)))

theorem baselineEffort_integrable (σ α : ℝ) :
    Integrable (fun x : Signal 4 => ‖α • x - x‖ ^ 2) (sourceLaw 4 σ) := by
  have h (x : Signal 4) : ‖α • x - x‖ ^ 2 = (α - 1) ^ 2 * ‖x‖ ^ 2 := by
    rw [show α • x - x = (α-1) • x by rw [sub_smul, one_smul], norm_smul,
      Real.norm_eq_abs,mul_pow,sq_abs]
  simp_rw [h]
  exact (source_square_integrable _ _).const_mul _

theorem senderImprovement_integrable (σ α : ℝ) (v : Signal 4) :
    Integrable (fun x : Signal 4 => ‖α • x - x‖ ^ 2 - ‖v - x‖ ^ 2) (sourceLaw 4 σ) := by
  have := sourceLaw_isGaussian 4 σ
  have h : MemLp (fun x : Signal 4 => v - x) 2 (sourceLaw 4 σ) :=
    (memLp_const v).sub ProbabilityTheory.IsGaussian.memLp_two_id
  exact (baselineEffort_integrable σ α).sub (h.integrable_norm_pow (by decide))

theorem cell_channelEffort (σ m z R α : ℝ) (o : OfferSchedule (Signal 4)) (q : LocalActions 4) :
    (∫ x, ‖α • x - x‖ ^ 2 ∂sourceLaw 4 σ) -
      channelEffort σ (policy (selectedSender σ m z R α) o q).toNonSignaling =
      Cell.activationWeight * ∑ i : Label, senderImprovement σ α (height σ R z • signalDirection i)
        (assigned signalDirection σ (fun _ => m) R i) := by
  let A := assigned signalDirection σ (fun _ => m) R
  let v := fun i => height σ R z • signalDirection i
  let F := fun i => (A i).indicator (fun x => ‖α • x - x‖ ^ 2 - ‖v i - x‖ ^ 2)
  have hm (i : Label) : MeasurableSet (A i) := assigned_measurable ..
  have hi (i : Label) (_ : i ∈ Finset.univ) : Integrable (F i) (sourceLaw 4 σ) :=
    (senderImprovement_integrable σ α (v i)).indicator (hm i)
  have hs := (integrable_finsetSum _ hi).const_mul Cell.activationWeight
  have he : expectedEffort (selectedSender σ m z R α) =
      fun x => ‖α • x - x‖ ^ 2 - Cell.activationWeight * ∑ i, F i x :=
    funext (expectedEffort_eval σ m z R α)
  have hit : Integrable (expectedEffort (selectedSender σ m z R α)) (sourceLaw 4 σ) := by
    rw [he]
    exact (baselineEffort_integrable σ α).sub hs
  rw [channelEffort_integral σ _ o q hit, he, integral_sub (baselineEffort_integrable σ α) hs,
    integral_const_mul,integral_finsetSum _ hi, sub_sub_cancel]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  exact integral_indicator (hm i)

#print axioms cell_channelEffort
end Journal.Receiver

