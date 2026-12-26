import GeneralRate.Witness
import NSGain.Effort

namespace Journal.SteeringGain

open Journal.Gaussian Journal.GeneralSteering Journal.GeneralRate Gaussian.Threshold
open ClassicalAchieve (affineEffort effortLimit)
open Journal.NSGain (channelEffort)
open MeasureTheory Filter Set
open scoped ENNReal Topology BigOperators

noncomputable section
variable {d n N : ℕ}

private theorem rowTrace_nonneg (D : SteeringData n N) (m u : Outcome N) :
    0 ≤ (aliceState D m u).trace.re := by
  rw [← bornWeight_row D m ∅ u]
  exact Finset.sum_nonneg (fun _ _ => bornWeight_nonneg D (by simp [OrthogonalOffers]) _ _ _)

private def expectedEffort (D : SteeringData n N) (e : Fin N → Signal d) (σ : ℝ)
    (m z : Fin N → ℝ) (t : ℝ) (x : Signal d) : ℝ :=
  let s := witnessSender e σ m z t
  ∑ u : Outcome N, (aliceState D (s.mode x) u).trace.re * ‖s.action u x - x‖ ^ 2

private theorem expectedEffort_nonneg (D : SteeringData n N) (e : Fin N → Signal d)
    (σ : ℝ) (m z : Fin N → ℝ) (t : ℝ) (x : Signal d) :
    0 ≤ expectedEffort D e σ m z t x :=
  Finset.sum_nonneg (fun _ _ => mul_nonneg (rowTrace_nonneg D _ _) (sq_nonneg _))

private def saving (D : SteeringData n N) (e : Fin N → Signal d) (σ : ℝ)
    (z : Fin N → ℝ) (t : ℝ) (i : Fin N) (x : Signal d) : ℝ :=
  activationWeight D i *
    (‖affineSlope σ t • x - x‖ ^ 2 - ‖centers e σ z (observationScale t) i - x‖ ^ 2)

private theorem expectedEffort_eq (D : SteeringData n N) (e : Fin N → Signal d)
    (σ : ℝ) (m z : Fin N → ℝ) (t : ℝ) (x : Signal d) :
    expectedEffort D e σ m z t x = ‖affineSlope σ t • x - x‖ ^ 2 -
      ∑ i, (sourceCell e σ m t i).indicator (saving D e σ z t i) x := by
  classical
  unfold expectedEffort
  change (∑ u : Outcome N, (aliceState D (sourceMode e σ m t x) u).trace.re *
    ‖(witnessSender e σ m z t).action u x - x‖ ^ 2) = _
  cases hm : sourceMode e σ m t x with
  | none =>
    have hx (i : Fin N) : x ∉ sourceCell e σ m t i := fun h => by
      have hh := (sourceMode_iff e σ m t x i).2 h
      rw [hm] at hh
      contradiction
    rw [Fintype.sum_option]
    simp [aliceState, D.rho_trace, indicator_of_notMem (hx _), witnessSender, plateauSender]
  | some i =>
    have hx := (sourceMode_iff e σ m t x i).1 hm
    rw [Fintype.sum_option, Finset.sum_eq_single i, Finset.sum_eq_single i]
    · rw [indicator_of_mem hx, alice_inactive, alice_active, Matrix.trace_sub, D.rho_trace]
      simp only [witnessSender, plateauSender, Complex.sub_re, Complex.one_re, saving, activationWeight]
      ring
    · intro j _ hj
      exact indicator_of_notMem (fun hjx =>
        Set.disjoint_left.mp (assigned_disjoint e m σ (observationScale t) hj) hjx hx) _
    · simp
    · intro j _ hj
      simp [aliceState, hj, Ne.symm hj]
    · simp

private theorem affine_displacement (σ α : ℝ) :
    Integrable (fun x : Signal d => ‖α • x - x‖ ^ 2) (sourceLaw d σ) := by
  have h (x : Signal d) : α • x - x = (α - 1) • x := by simp [sub_smul]
  simp_rw [h, norm_smul, mul_pow]
  exact (source_square_integrable d σ).const_mul _

private theorem center_displacement (σ : ℝ) (c : Signal d) :
    Integrable (fun x : Signal d => ‖c - x‖ ^ 2) (sourceLaw d σ) := by
  simpa [sub_eq_add_neg, add_comm] using LinearControl.integrable_source_affine_sq σ
    (-ContinuousLinearMap.id ℝ (Signal d)) c

private theorem saving_integrable (D : SteeringData n N) (e : Fin N → Signal d) (σ : ℝ)
    (m z : Fin N → ℝ) (t : ℝ) (i : Fin N) :
    Integrable ((sourceCell e σ m t i).indicator (saving D e σ z t i)) (sourceLaw d σ) :=
  (((affine_displacement σ (affineSlope σ t)).sub
    (center_displacement σ (centers e σ z (observationScale t) i))).const_mul _).indicator
    (sourceCell_measurable e σ m t i)

private theorem expectedEffort_integrable (D : SteeringData n N) (e : Fin N → Signal d)
    (σ : ℝ) (m z : Fin N → ℝ) (t : ℝ) : Integrable (expectedEffort D e σ m z t) (sourceLaw d σ) := by
  rw [funext (expectedEffort_eq D e σ m z t)]
  exact (affine_displacement σ (affineSlope σ t)).sub
    (integrable_finsetSum _ (fun i _ => saving_integrable D e σ m z t i))

private theorem channelEffort_eq (D : SteeringData n N) (e : Fin N → Signal d) (σ : ℝ)
    (m z : Fin N → ℝ) (r t : ℝ) :
    channelEffort σ (witness D e σ m z r t).toNonSignaling =
      ∫ x, expectedEffort D e σ m z t x ∂sourceLaw d σ := by
  let p := (witness D e σ m z r t).toNonSignaling
  let f : (Signal d × Signal d) × Signal d → ℝ≥0∞ := fun q =>
    ENNReal.ofReal (‖q.1.2 - q.1.1‖ ^ 2)
  have hf : Measurable f := by unfold f; fun_prop
  have h := actualLaw_lintegral_sender_noise σ p hf
  have hz (x u : Signal d) : (∫⁻ q, f ((x,u), q) * noiseLikelihood q) =
      ENNReal.ofReal (‖u - x‖ ^ 2) := by
    change (∫⁻ q : Signal d, ENNReal.ofReal (‖u - x‖ ^ 2) * noiseLikelihood q) = _
    rw [lintegral_const_mul _ (noiseLikelihood_measurable d), noiseLikelihood_integrates_to_one, mul_one]
  simp_rw [hz] at h
  have hh (x : Signal d) : (∫⁻ u, ENNReal.ofReal (‖u - x‖ ^ 2) ∂p.senderMarginal x) =
      ENNReal.ofReal (expectedEffort D e σ m z t x) := by
    have hm : Measurable (fun u : Signal d => ENNReal.ofReal (‖u - x‖ ^ 2)) := by fun_prop
    unfold NonSignalingPolicy.senderMarginal
    rw [lintegral_map hm measurable_fst]
    change (∫⁻ uv : Signal d × Signal d, ENNReal.ofReal (‖uv.1 - x‖ ^ 2) ∂
      (policy D (witnessSender e σ m z t) (witnessOffers D e σ z r t)
        (witnessReceiver D e σ m z t)).joint (x,0)) = _
    rw [joint_atoms, expectedEffort, ENNReal.ofReal_sum_of_nonneg (fun u _ =>
      mul_nonneg (rowTrace_nonneg D _ u) (sq_nonneg _))]
    simp only [lintegral_finsetSum_measure, lintegral_smul_measure, lintegral_dirac, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro u _
    rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg (fun v _ =>
      bornWeight_nonneg D ((witnessOffers D e σ z r t).orthogonal 0) _ u v),
      bornWeight_row, ENNReal.ofReal_mul (rowTrace_nonneg D _ u)]
  simp_rw [hh] at h
  rw [← ofReal_integral_eq_lintegral_ofReal (expectedEffort_integrable D e σ m z t)
    (ae_of_all _ (expectedEffort_nonneg D e σ m z t))] at h
  exact (congrArg ENNReal.toReal h).trans
    (ENNReal.toReal_ofReal (integral_nonneg (expectedEffort_nonneg D e σ m z t)))

/-- Exact effort savings of the original physical witness. -/
theorem effort_difference (D : SteeringData n N) (e : Fin N → Signal d) (σ : ℝ)
    (m z : Fin N → ℝ) (r t : ℝ) :
    affineEffort d σ t - channelEffort σ (witness D e σ m z r t).toNonSignaling =
      ∑ i, activationWeight D i * senderImprovement σ (affineSlope σ t)
        (centers e σ z (observationScale t) i) (sourceCell e σ m t i) := by
  rw [channelEffort_eq, affineEffort]
  simp_rw [expectedEffort_eq]
  rw [integral_sub (affine_displacement σ (affineSlope σ t))
    (integrable_finsetSum _ (fun i _ => saving_integrable D e σ m z t i)), sub_sub_cancel,
    integral_finsetSum _ (fun i _ => saving_integrable D e σ m z t i)]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_indicator (sourceCell_measurable e σ m t i)]
  exact integral_const_mul _ _

/-- The leading effort term uses the activation weight and the independent
mass and height parameters of each label. -/
theorem effort_gain_limit (D : SteeringData n N) (e : Fin N → Signal d)
    (he : ∀ i, ‖e i‖ = 1) (hinj : Function.Injective e) {σ : ℝ} (hσ : 1 / 2 < σ)
    (m z : Fin N → ℝ) (hm : ∀ i, 0 < m i) (r : ℝ) :
    Tendsto (fun t => (affineEffort d σ t - channelEffort σ (witness D e σ m z r t).toNonSignaling) /
      rareMassScale σ t) cheapLimit
      (𝓝 (∑ i, activationWeight D i * effortLimit σ (m i) (z i))) := by
  have h (i : Fin N) (_ : i ∈ Finset.univ) :=
    (senderImprovement_limit e m hσ he hinj i (hm i) (z i) (affineSlope_limit σ)).const_mul
      (activationWeight D i)
  apply (tendsto_finsetSum Finset.univ h).congr
  intro t
  rw [effort_difference, Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => (mul_div_assoc ..).symm

#print axioms effort_difference
#print axioms effort_gain_limit

end
end Journal.SteeringGain
