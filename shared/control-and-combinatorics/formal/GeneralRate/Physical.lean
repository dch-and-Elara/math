import GeneralRate.Cost

namespace Journal.GeneralRate

open Journal.Gaussian Journal.GeneralSteering Gaussian.Threshold MeasureTheory Filter Set
open scoped ENNReal Topology BigOperators

variable {d n N : ℕ}

/-- The contribution of the active sender label on the miss event in the
labelled expansion of the physical law. Its noise variable here is the
observation minus the actual plateau action. -/
noncomputable def activeMissTracking (D : SteeringData n N) (e : Fin N → Signal d)
    (σ : ℝ) (m z : Fin N → ℝ) (r t : ℝ) (i : Fin N) : ℝ≥0∞ :=
  let c := centers e σ z (observationScale t) i
  ∫⁻ x in sourceCell e σ m t i, ∫⁻ y,
    noiseLikelihood (y - c) *
      (missEvent D e σ z r (observationScale t) i).indicator (fun q =>
        ∑ v : Outcome N,
          ENNReal.ofReal (bornWeight D ((witnessSender e σ m z t).mode x)
            ((witnessOffers D e σ z r t).labels (c + q)) (some i) v) *
          ENNReal.ofReal (‖c - (witnessReceiver D e σ m z t).action v (c + q)‖ ^ 2))
        (y - c) ∂volume ∂sourceLaw d σ

theorem activeMissTracking_le_eventually (D : SteeringData n N) (e : Fin N → Signal d)
    {σ : ℝ} (hσ : 1 / 2 < σ) (he : ∀ i, ‖e i‖ = 1) (m z : Fin N → ℝ) (r : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t in cheapLimit, ∀ i,
      activeMissTracking D e σ m z r t i ≤ ENNReal.ofReal (C * missPenalty D e σ m z r t i) := by
  obtain ⟨C, hC, h⟩ := witness_miss_tracking_integrand_bound_eventually D e hσ he m z r
  refine ⟨C, hC, ?_⟩
  filter_upwards [h] with t ht
  intro i
  let R := observationScale t
  let c := centers e σ z R i
  let E := missEvent D e σ z r R i
  let U := sourceCell e σ m t i
  let f (q : Signal d) := ENNReal.ofReal (C * missBound R q)
  have hE : MeasurableSet E := missEvent_measurable D e σ z r R i
  have hU : MeasurableSet U := sourceCell_measurable e σ m t i
  have hf : Measurable f := (measurable_const.mul (missBound_measurable d R)).ennreal_ofReal
  let w := ENNReal.ofReal (activationWeight D i)
  let K := ∫⁻ q in E, f q ∂sourceLaw d 1
  have hw : 0 ≤ activationWeight D i := by
    rw [← active_probability D ∅ i]
    exact Finset.sum_nonneg (fun _ _ => bornWeight_nonneg D (by simp [OrthogonalOffers]) _ _ _)
  have hinner (x : Signal d) (hx : x ∈ U) :
      (∫⁻ y, noiseLikelihood (y - c) * E.indicator (fun q =>
        ∑ v : Outcome N,
          ENNReal.ofReal (bornWeight D ((witnessSender e σ m z t).mode x)
            ((witnessOffers D e σ z r t).labels (c + q)) (some i) v) *
          ENNReal.ofReal (‖c - (witnessReceiver D e σ m z t).action v (c + q)‖ ^ 2))
        (y - c) ∂volume) ≤ w * K := by
    calc
      _ ≤ ∫⁻ y, noiseLikelihood (y - c) * (w * E.indicator f (y - c)) ∂volume := by
        apply lintegral_mono
        intro y
        apply mul_le_mul' le_rfl
        by_cases hy : y - c ∈ E
        · rw [indicator_of_mem hy, indicator_of_mem hy]
          have hnonneg (v : Outcome N) :
              0 ≤ bornWeight D ((witnessSender e σ m z t).mode x)
                ((witnessOffers D e σ z r t).labels (c + (y - c))) (some i) v :=
            bornWeight_nonneg D ((witnessOffers D e σ z r t).orthogonal _) _ _ _
          dsimp only [w, f]
          rw [← ENNReal.ofReal_mul hw]
          simp_rw [← ENNReal.ofReal_mul (hnonneg _)]
          rw [← ENNReal.ofReal_sum_of_nonneg (fun v _ => mul_nonneg (hnonneg v) (sq_nonneg _))]
          exact ENNReal.ofReal_le_ofReal (ht i x (y - c) hx)
        · rw [indicator_of_notMem hy, indicator_of_notMem hy, mul_zero]
      _ = _ := by
        let T (q : Signal d) := w * E.indicator f q
        have hT : Measurable T := measurable_const.mul (hf.indicator hE)
        calc
          _ = ∫⁻ q, noiseLikelihood q * T q :=
            lintegral_sub_right_eq_self (μ := volume) (fun q => noiseLikelihood q * T q) c
          _ = ∫⁻ q, T q ∂sourceLaw d 1 := (physical_noise_test hT).symm
          _ = _ := by
            dsimp only [T, K]
            rw [lintegral_const_mul _ (hf.indicator hE), lintegral_indicator hE]
  have hle : activeMissTracking D e σ m z r t i ≤ w * K * sourceLaw d σ U := by
    unfold activeMissTracking
    rw [← setLIntegral_const U (w * K)]
    apply lintegral_mono_ae
    rw [ae_restrict_iff' hU]
    exact ae_of_all _ hinner
  refine hle.trans_eq ?_
  have hk : K = ENNReal.ofReal (C * missIntegral D e σ z r R i) := by
    dsimp only [K, f]
    rw [← ofReal_integral_eq_lintegral_ofReal
      ((missBound_integrable d R).const_mul C).restrict
      (ae_of_all _ fun q => mul_nonneg hC (missBound_nonneg R q)), integral_const_mul]
    rfl
  rw [hk, show sourceLaw d σ U = ENNReal.ofReal (assignedMass e σ m t i) from
    (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm]
  dsimp only [w, missPenalty]
  have hmiss : 0 ≤ missIntegral D e σ z r R i := integral_nonneg (missBound_nonneg R)
  rw [← ENNReal.ofReal_mul hw, ← ENNReal.ofReal_mul (mul_nonneg hw (mul_nonneg hC hmiss))]
  congr 1
  ring

/-- The physical missed-active tracking cost is o(tP) for every label,
including incompatible pairs at the critical separation. -/
theorem activeMissTracking_limit (D : SteeringData n N) (e : Fin N → Signal d) {σ r : ℝ}
    (hσ : 1 / 2 < σ) (hr : 1 < r) (he : ∀ i, ‖e i‖ = 1) (hinj : Function.Injective e)
    (hclose : CloseOrthogonal D e σ) (m z : Fin N → ℝ) (i : Fin N) (hm : 0 < m i) :
    Tendsto (fun t => (activeMissTracking D e σ m z r t i).toReal / (t * rareMassScale σ t))
      cheapLimit (𝓝 0) := by
  obtain ⟨C, hC, h⟩ := activeMissTracking_le_eventually D e hσ he m z r
  have hlimit := (missPenalty_limit D e hσ hr he hinj hclose m z i hm).const_mul C
  rw [mul_zero] at hlimit
  have hpos : ∀ᶠ t : ℝ in cheapLimit, 0 ≤ t * rareMassScale σ t := by
    have ht : ∀ᶠ t : ℝ in cheapLimit, 0 < t :=
      eventually_cheapLimit_iff.mpr ⟨1, zero_lt_one, fun _ ht _ => ht⟩
    filter_upwards [ht, observationScale_tendsto.eventually (eventually_gt_atTop (0 : ℝ))] with t ht hR
    exact mul_nonneg ht.le (sourceMass_pos σ hR).le
  refine squeeze_zero' (hpos.mono (fun _ ht => div_nonneg ENNReal.toReal_nonneg ht)) ?_ hlimit
  filter_upwards [h, hpos] with t ht ht₀
  have hw : 0 ≤ activationWeight D i := by
    rw [← active_probability D ∅ i]
    exact Finset.sum_nonneg (fun _ _ => bornWeight_nonneg D (by simp [OrthogonalOffers]) _ _ _)
  have hp : 0 ≤ missPenalty D e σ m z r t i :=
    mul_nonneg (mul_nonneg (assignedMass_nonneg e σ m t i) hw)
      (integral_nonneg (missBound_nonneg _))
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ ht₀
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (ht i)).trans_eq
    (ENNReal.toReal_ofReal (mul_nonneg hC hp))

/-- The same missed tracking term as a restriction of the actual-law
label sum: restrict the source to its assigned cell, the observation
to missed offers, and the sender to the active branch. -/
theorem activeMissTracking_eq_labelled (D : SteeringData n N) (e : Fin N → Signal d)
    (σ : ℝ) (m z : Fin N → ℝ) (r t : ℝ) (i : Fin N) :
    activeMissTracking D e σ m z r t i =
      ∫⁻ x in sourceCell e σ m t i,
        ∫⁻ y in {y | i ∉ (witnessOffers D e σ z r t).labels y},
          ∑ v : Outcome N,
            ENNReal.ofReal (bornWeight D ((witnessSender e σ m z t).mode x)
              ((witnessOffers D e σ z r t).labels y) (some i) v) *
              (noiseLikelihood (y - (witnessSender e σ m z t).action (some i) x) *
                ENNReal.ofReal (‖(witnessSender e σ m z t).action (some i) x -
                  (witnessReceiver D e σ m z t).action v y‖ ^ 2)) ∂volume ∂sourceLaw d σ := by
  let c := centers e σ z (observationScale t) i
  let E := missEvent D e σ z r (observationScale t) i
  let G := {y | i ∉ (witnessOffers D e σ z r t).labels y}
  have hG : MeasurableSet G :=
    (witnessOffers D e σ z r t).measurable_labels (Set.to_countable {s | i ∉ s}).measurableSet
  unfold activeMissTracking
  apply lintegral_congr
  intro x
  let F (y : Signal d) := ∑ v : Outcome N,
    ENNReal.ofReal (bornWeight D ((witnessSender e σ m z t).mode x)
      ((witnessOffers D e σ z r t).labels y) (some i) v) *
        (noiseLikelihood (y - c) * ENNReal.ofReal (‖c - (witnessReceiver D e σ m z t).action v y‖ ^ 2))
  change (∫⁻ y, noiseLikelihood (y - c) * E.indicator (fun q => ∑ v : Outcome N,
    ENNReal.ofReal (bornWeight D ((witnessSender e σ m z t).mode x)
      ((witnessOffers D e σ z r t).labels (c + q)) (some i) v) *
      ENNReal.ofReal (‖c - (witnessReceiver D e σ m z t).action v (c + q)‖ ^ 2)) (y - c)) =
    ∫⁻ y in G, F y
  rw [← lintegral_indicator hG]
  apply lintegral_congr
  intro y
  have hy' : c + (y - c) = y := by abel
  have hmem : y - c ∈ E ↔ y ∈ G := by
    change (i ∉ (witnessOffers D e σ z r t).labels (c + (y - c))) ↔
      (i ∉ (witnessOffers D e σ z r t).labels y)
    rw [hy']
  by_cases hy : y ∈ G
  · rw [indicator_of_mem (hmem.2 hy), indicator_of_mem hy, hy', Finset.mul_sum]
    unfold F
    apply Finset.sum_congr rfl
    intro v _
    ac_rfl
  · rw [indicator_of_notMem (fun hz => hy (hmem.1 hz)), indicator_of_notMem hy, mul_zero]

/-- The total missed-active contribution of the finite witness is o(tP). -/
theorem total_activeMissTracking_limit (D : SteeringData n N) (e : Fin N → Signal d) {σ r : ℝ}
    (hσ : 1 / 2 < σ) (hr : 1 < r) (he : ∀ i, ‖e i‖ = 1) (hinj : Function.Injective e)
    (hclose : CloseOrthogonal D e σ) (m z : Fin N → ℝ) (hm : ∀ i, 0 < m i) :
    Tendsto (fun t => (∑ i, activeMissTracking D e σ m z r t i).toReal / (t * rareMassScale σ t))
      cheapLimit (𝓝 0) := by
  have hsum := tendsto_finsetSum (Finset.univ : Finset (Fin N)) (fun i _ =>
    activeMissTracking_limit D e hσ hr he hinj hclose m z i (hm i))
  simp only [Finset.sum_const_zero] at hsum
  apply hsum.congr'
  obtain ⟨C, _, h⟩ := activeMissTracking_le_eventually D e hσ he m z r
  filter_upwards [h] with t ht
  rw [ENNReal.toReal_sum (fun i _ => (lt_of_le_of_lt (ht i) ENNReal.ofReal_lt_top).ne)]
  exact (Finset.sum_div _ _ _).symm

theorem missEvent_probability_cheapLimit (D : SteeringData n N) (e : Fin N → Signal d)
    {σ r : ℝ} (hσ : 1 / 2 < σ) (hr : 1 < r) (he : ∀ i, ‖e i‖ = 1)
    (hclose : CloseOrthogonal D e σ) (z : Fin N → ℝ) (i : Fin N) :
    Tendsto (fun t => observationScale t ^ 2 *
      (sourceLaw d 1).real (missEvent D e σ z r (observationScale t) i) / t) cheapLimit (𝓝 0) := by
  have h := (missEvent_probability_limit D e hσ hr he hclose z i).comp observationScale_tendsto
  apply h.congr'
  apply eventually_cheapLimit_iff.mpr
  refine ⟨1, zero_lt_one, fun t ht ht₁ => ?_⟩
  simp only [Function.comp_def, tariff_observationScale ht ht₁.le]

#print axioms activeMissTracking_eq_labelled
#print axioms total_activeMissTracking_limit
#print axioms missEvent_probability_cheapLimit
#print axioms activeMissTracking_le_eventually
#print axioms activeMissTracking_limit

end Journal.GeneralRate
