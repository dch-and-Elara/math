import GeneralRate.Physical

namespace Journal.GeneralRate

open Journal.Gaussian Journal.GeneralSteering Gaussian.Threshold MeasureTheory Filter Set
open scoped ENNReal Topology BigOperators

variable {d n N : ℕ}

private noncomputable def labelledTracking (D : SteeringData n N) (e : Fin N → Signal d)
    (σ : ℝ) (m z : Fin N → ℝ) (r t : ℝ) (u : Outcome N)
    (xy : Signal d × Signal d) : ℝ≥0∞ :=
  let s := witnessSender e σ m z t
  let o := witnessOffers D e σ z r t
  let b := witnessReceiver D e σ m z t
  ∑ v : Outcome N, ENNReal.ofReal (bornWeight D (s.mode xy.1) (o.labels xy.2) u v) *
    (noiseLikelihood (xy.2 - s.action u xy.1) *
      ENNReal.ofReal (‖s.action u xy.1 - b.action v xy.2‖ ^ 2))

private theorem measurable_labelledTracking (D : SteeringData n N) (e : Fin N → Signal d)
    (σ : ℝ) (m z : Fin N → ℝ) (r t : ℝ) (u : Outcome N) :
    Measurable (labelledTracking D e σ m z r t u) := by
  unfold labelledTracking
  apply Finset.measurable_fun_sum
  intro v _
  apply (measurable_bornWeight D (witnessSender e σ m z t) (witnessOffers D e σ z r t) u v).ennreal_ofReal.mul
  have hU : Measurable (fun xy : Signal d × Signal d => (witnessSender e σ m z t).action u xy.1) :=
    ((witnessSender e σ m z t).measurable_action u).comp measurable_fst
  have hV : Measurable (fun xy : Signal d × Signal d => (witnessReceiver D e σ m z t).action v xy.2) :=
    ((witnessReceiver D e σ m z t).measurable_action v).comp measurable_snd
  exact ((noiseLikelihood_measurable d).comp (measurable_snd.sub hU)).mul
    (((hU.sub hV).norm.pow_const 2).ennreal_ofReal)

private noncomputable def omittedRegion (D : SteeringData n N) (e : Fin N → Signal d)
    (σ : ℝ) (m z : Fin N → ℝ) (r t : ℝ) : Outcome N → Set (Signal d × Signal d)
  | none => ∅
  | some i => sourceCell e σ m t i ×ˢ {y | i ∉ (witnessOffers D e σ z r t).labels y}

private theorem omittedRegion_measurable (D : SteeringData n N) (e : Fin N → Signal d)
    (σ : ℝ) (m z : Fin N → ℝ) (r t : ℝ) (u : Outcome N) :
    MeasurableSet (omittedRegion D e σ m z r t u) := by
  cases u with
  | none => exact MeasurableSet.empty
  | some i =>
    exact (sourceCell_measurable e σ m t i).prod
      ((witnessOffers D e σ z r t).measurable_labels (Set.to_countable {s | i ∉ s}).measurableSet)

/-- Tracking cost with the missed active branches omitted. The other
branches retain their actual Born weights and actual likelihoods. -/
noncomputable def retainedTracking (D : SteeringData n N) (e : Fin N → Signal d)
    (σ : ℝ) (m z : Fin N → ℝ) (r t : ℝ) : ℝ≥0∞ :=
  ∫⁻ xy, ∑ u : Outcome N, (omittedRegion D e σ m z r t u)ᶜ.indicator
    (labelledTracking D e σ m z r t u) xy ∂(sourceLaw d σ).prod volume

/-- The contribution shown to be o(tP) is exactly the term removed from
the original physical tracking integral. -/
theorem witness_tracking_split (D : SteeringData n N) (e : Fin N → Signal d)
    (σ : ℝ) (m z : Fin N → ℝ) (r t : ℝ) :
    (∫⁻ s, ENNReal.ofReal (‖s.2.1 - s.2.2‖ ^ 2)
      ∂actualLaw σ (witness D e σ m z r t).toNonSignaling) =
      (∑ i, activeMissTracking D e σ m z r t i) + retainedTracking D e σ m z r t := by
  classical
  let μ : Measure (Signal d × Signal d) := (sourceLaw d σ).prod volume
  let L := labelledTracking D e σ m z r t
  let S := omittedRegion D e σ m z r t
  let M (u : Outcome N) := (S u).indicator (L u)
  let K (u : Outcome N) := (S u)ᶜ.indicator (L u)
  have hL (u : Outcome N) : Measurable (L u) := measurable_labelledTracking D e σ m z r t u
  have hS (u : Outcome N) : MeasurableSet (S u) := omittedRegion_measurable D e σ m z r t u
  have hM (u : Outcome N) : Measurable (M u) := (hL u).indicator (hS u)
  have hsplit (xy : Signal d × Signal d) :
      (∑ u, L u xy) = (∑ u, M u xy) + (∑ u, K u xy) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro u _
    by_cases hu : xy ∈ S u <;> simp [M, K, hu]
  have htrack : (∫⁻ s : Transcript d, ENNReal.ofReal (‖s.2.1 - s.2.2‖ ^ 2)
      ∂actualLaw σ (witness D e σ m z r t).toNonSignaling) =
      ∫⁻ xy, ∑ u, L u xy ∂μ := by
    let f (s : Transcript d) := ENNReal.ofReal (‖s.2.1 - s.2.2‖ ^ 2)
    have hf : Measurable f := by dsimp only [f]; fun_prop
    change (∫⁻ s, f s ∂actualLaw σ (policy D (witnessSender e σ m z t)
      (witnessOffers D e σ z r t) (witnessReceiver D e σ m z t)).toNonSignaling) = _
    rw [Journal.GeneralSteering.actualLaw_lintegral D σ _ _ _ hf]
    have hsum : Measurable (fun xy => ∑ u, L u xy) := Finset.measurable_fun_sum _ (fun u _ => hL u)
    rw [show μ = (sourceLaw d σ).prod volume from rfl, lintegral_prod _ hsum.aemeasurable]
    rfl
  have hmiss (i : Fin N) : (∫⁻ xy, M (some i) xy ∂μ) = activeMissTracking D e σ m z r t i := by
    rw [show M (some i) = (S (some i)).indicator (L (some i)) from rfl,
      lintegral_indicator (hS _)]
    change (∫⁻ xy in sourceCell e σ m t i ×ˢ {y | i ∉ (witnessOffers D e σ z r t).labels y},
      L (some i) xy ∂(sourceLaw d σ).prod volume) = _
    rw [← Measure.prod_restrict, lintegral_prod _ (hL _).aemeasurable]
    exact (activeMissTracking_eq_labelled D e σ m z r t i).symm
  rw [htrack]
  simp_rw [hsplit]
  rw [lintegral_add_left (Finset.measurable_fun_sum _ (fun u _ => hM u)),
    lintegral_finsetSum _ (fun u _ => hM u), Fintype.sum_option]
  have hnone : (∫⁻ xy, M none xy ∂μ) = 0 := by simp [M, S, omittedRegion]
  rw [hnone, zero_add]
  simp only [hmiss]
  rfl

/-- Removing the missed active branches changes the actual receiver
tracking cost by o(tP) in the general finite-matrix witness. -/
theorem witness_tracking_minus_retained_limit (D : SteeringData n N)
    (e : Fin N → Signal d) {σ r : ℝ} (hσ : 1 / 2 < σ) (hr : 1 < r)
    (he : ∀ i, ‖e i‖ = 1) (hinj : Function.Injective e)
    (hclose : CloseOrthogonal D e σ) (m z : Fin N → ℝ) (hm : ∀ i, 0 < m i) :
    Tendsto (fun t =>
      ((∫⁻ s, ENNReal.ofReal (‖s.2.1 - s.2.2‖ ^ 2)
          ∂actualLaw σ (witness D e σ m z r t).toNonSignaling).toReal -
        (retainedTracking D e σ m z r t).toReal) / (t * rareMassScale σ t))
      cheapLimit (𝓝 0) := by
  apply (total_activeMissTracking_limit D e hσ hr he hinj hclose m z hm).congr
  intro t
  have h := (policyCost_finite_of_moments (t := 0) (witness_finiteMoments D e σ m z r t)).ne
  have hF : (∫⁻ s, ENNReal.ofReal (‖s.2.1 - s.2.2‖ ^ 2)
      ∂actualLaw σ (witness D e σ m z r t).toNonSignaling) ≠ ⊤ := by
    simpa only [policyCost, ENNReal.ofReal_zero, zero_mul, zero_add] using h
  rw [witness_tracking_split] at hF ⊢
  obtain ⟨hMiss, hRet⟩ := ENNReal.add_ne_top.1 hF
  rw [ENNReal.toReal_add hMiss hRet, add_sub_cancel_right]

#print axioms witness_tracking_minus_retained_limit
#print axioms skipped_pair_limit_unequal
#print axioms missEvent_probability_cheapLimit
#print axioms assignedMass_limit
#print axioms quantumValue_le_witness_cost
#print axioms total_activeMissTracking_limit
#print axioms witness_tracking_split

end Journal.GeneralRate
