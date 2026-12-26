import GeneralRate.Assembly
import NSGain.Overlap

namespace Journal.SteeringGain

open Journal.Gaussian Journal.GeneralSteering Journal.GeneralRate Gaussian.Threshold
open MeasureTheory Set
open ClassicalAchieve (atom atom_measurable affineTrackAt affineTrack baseAction)
open scoped ENNReal BigOperators

noncomputable section
variable {d n N : ℕ}

def offerSet (D : SteeringData n N) (e : Fin N → Signal d) (σ : ℝ)
    (z : Fin N → ℝ) (r t : ℝ) (i : Fin N) : Set (Signal d) :=
  {y | i ∈ (witnessOffers D e σ z r t).labels y}

theorem offerSet_measurable (D : SteeringData n N) (e : Fin N → Signal d) (σ : ℝ)
    (z : Fin N → ℝ) (r t : ℝ) (i : Fin N) :
    MeasurableSet (offerSet D e σ z r t i) :=
  (witnessOffers D e σ z r t).measurable_labels
    (Set.to_countable {s | i ∈ s}).measurableSet

theorem activation_nonneg (D : SteeringData n N) (i : Fin N) : 0 ≤ activationWeight D i := by
  rw [← active_probability D ∅ i]
  exact Finset.sum_nonneg (fun _ _ => bornWeight_nonneg D (by simp [OrthogonalOffers]) _ _ _)

theorem offer_nonneg (D : SteeringData n N) (i : Fin N) : 0 ≤ offerWeight D i :=
  (activation_nonneg D i).trans (activationWeight_le_offerWeight D i)

def centralDensity (D : SteeringData n N) (σ t : ℝ) (i : Fin N) (y : Signal d) : ℝ :=
  offerWeight D i * GeneralRate.backing σ t y

def activeDensity (D : SteeringData n N) (e : Fin N → Signal d) (σ : ℝ)
    (m z : Fin N → ℝ) (t : ℝ) (i : Fin N) (y : Signal d) : ℝ :=
  activationWeight D i * assignedMass e σ m t i *
    (noiseLikelihood (y - centers e σ z (observationScale t) i)).toReal

theorem centralDensity_nonneg (D : SteeringData n N) (σ t : ℝ) (i : Fin N) (y : Signal d) :
    0 ≤ centralDensity D σ t i y := mul_nonneg (offer_nonneg D i) (backing_pos σ t y).le

theorem activeDensity_nonneg (D : SteeringData n N) (e : Fin N → Signal d) (σ : ℝ)
    (m z : Fin N → ℝ) (t : ℝ) (i : Fin N) (y : Signal d) :
    0 ≤ activeDensity D e σ m z t i y :=
  mul_nonneg (mul_nonneg (activation_nonneg D i) (assignedMass_nonneg e σ m t i)) ENNReal.toReal_nonneg

def overlapIntegrand (D : SteeringData n N) (e : Fin N → Signal d) (σ : ℝ)
    (m z : Fin N → ℝ) (t : ℝ) (i : Fin N) (y : Signal d) : ℝ≥0∞ :=
  ENNReal.ofReal (overlapFactor (centralDensity D σ t i y) (activeDensity D e σ m z t i y) *
    ‖centers e σ z (observationScale t) i - baseAction σ t y‖ ^ 2)

def offeredOverlap (D : SteeringData n N) (e : Fin N → Signal d) (σ : ℝ)
    (m z : Fin N → ℝ) (r t : ℝ) (i : Fin N) : ℝ≥0∞ :=
  ∫⁻ y in offerSet D e σ z r t i, overlapIntegrand D e σ m z t i y

private theorem overlapIntegrand_measurable (D : SteeringData n N) (e : Fin N → Signal d)
    (σ : ℝ) (m z : Fin N → ℝ) (t : ℝ) (i : Fin N) :
    Measurable (overlapIntegrand D e σ m z t i) := by
  have h₀ := backing_measurable (d := d) σ t
  have hu := ClassicalAchieve.baseAction_measurable (d := d) σ t
  have hnoise : Measurable (fun y : Signal d =>
      (noiseLikelihood (y - centers e σ z (observationScale t) i)).toReal) :=
    ((noiseLikelihood_measurable d).comp (measurable_id.sub measurable_const)).ennreal_toReal
  unfold overlapIntegrand centralDensity activeDensity overlapFactor
  fun_prop

private def recProb (D : SteeringData n N) (e : Fin N → Signal d) (σ : ℝ)
    (z : Fin N → ℝ) (r t : ℝ) (y : Signal d) (v : Outcome N) : ℝ≥0∞ :=
  ENNReal.ofReal ((D.rho * bobEffect D ((witnessOffers D e σ z r t).labels y) v).trace.re)

private theorem recProb_total (D : SteeringData n N) (e : Fin N → Signal d) (σ : ℝ)
    (z : Fin N → ℝ) (r t : ℝ) (y : Signal d) :
    (∑ v : Outcome N, recProb D e σ z r t y v) = 1 := by
  let S := (witnessOffers D e σ z r t).labels y
  have hn (v : Outcome N) : 0 ≤ (D.rho * bobEffect D S v).trace.re :=
    bornPairing_nonneg D.rho_positive (bobEffect_positive D ((witnessOffers D e σ z r t).orthogonal y) v)
  unfold recProb
  rw [← ENNReal.ofReal_sum_of_nonneg (fun v _ => hn v), ← Complex.re_sum, ← Matrix.trace_sum,
    ← Finset.mul_sum, bobEffect_total, mul_one, D.rho_trace, Complex.one_re, ENNReal.ofReal_one]

private def keptRegion (D : SteeringData n N) (e : Fin N → Signal d) (σ : ℝ)
    (m z : Fin N → ℝ) (r t : ℝ) : Outcome N → Set (Signal d × Signal d)
  | none => ∅ᶜ
  | some i => (sourceCell e σ m t i ×ˢ (offerSet D e σ z r t i)ᶜ)ᶜ

private theorem keptRegion_measurable (D : SteeringData n N) (e : Fin N → Signal d) (σ : ℝ)
    (m z : Fin N → ℝ) (r t : ℝ) (u : Outcome N) : MeasurableSet (keptRegion D e σ m z r t u) := by
  cases u with
  | none => exact MeasurableSet.empty.compl
  | some i => exact ((sourceCell_measurable e σ m t i).prod
      (offerSet_measurable D e σ z r t i).compl).compl

private def rawRow (D : SteeringData n N) (e : Fin N → Signal d) (σ : ℝ)
    (m z : Fin N → ℝ) (r t : ℝ) (u : Outcome N) (xy : Signal d × Signal d) : ℝ≥0∞ :=
  let s := witnessSender e σ m z t
  let o := witnessOffers D e σ z r t
  let b := witnessReceiver D e σ m z t
  ∑ v : Outcome N, ENNReal.ofReal (bornWeight D (s.mode xy.1) (o.labels xy.2) u v) *
    atom xy.2 (s.action u xy.1) (b.action v xy.2)

private theorem rawRow_measurable (D : SteeringData n N) (e : Fin N → Signal d) (σ : ℝ)
    (m z : Fin N → ℝ) (r t : ℝ) (u : Outcome N) :
    Measurable (rawRow D e σ m z r t u) := by
  unfold rawRow
  exact Finset.measurable_fun_sum _ (fun v _ =>
    (measurable_bornWeight D (witnessSender e σ m z t) (witnessOffers D e σ z r t) u v).ennreal_ofReal.mul
      (atom_measurable measurable_snd (((witnessSender e σ m z t).measurable_action u).comp measurable_fst)
        (((witnessReceiver D e σ m z t).measurable_action v).comp measurable_snd)))

private theorem rawRow_none_le (D : SteeringData n N) (e : Fin N → Signal d) (σ : ℝ)
    (m z : Fin N → ℝ) (r t : ℝ) (x y : Signal d) :
    rawRow D e σ m z r t none (x, y) ≤
      ∑ v : Outcome N, recProb D e σ z r t y v *
        atom y (affineSlope σ t • x) ((witnessReceiver D e σ m z t).action v y) := by
  unfold rawRow
  apply Finset.sum_le_sum
  intro v _
  apply mul_le_mul_of_nonneg_right _ zero_le
  apply ENNReal.ofReal_le_ofReal
  rw [← bornWeight_column]
  exact Finset.single_le_sum
    (fun u _ => bornWeight_nonneg D ((witnessOffers D e σ z r t).orthogonal y) _ u v)
    (Finset.mem_univ none)

private theorem rawRow_some_kept (D : SteeringData n N) (e : Fin N → Signal d) (σ : ℝ)
    (m z : Fin N → ℝ) (r t : ℝ) (i : Fin N) (x y : Signal d) :
    (keptRegion D e σ m z r t (some i)).indicator (rawRow D e σ m z r t (some i)) (x, y) =
      (sourceCell e σ m t i).indicator (fun _ => (offerSet D e σ z r t i).indicator
        (fun q => ENNReal.ofReal (activationWeight D i) *
          atom q (centers e σ z (observationScale t) i)
            ((witnessReceiver D e σ m z t).action (some i) q)) y) x := by
  classical
  let s := witnessOffers D e σ z r t
  by_cases hx : x ∈ sourceCell e σ m t i
  · have hm : (witnessSender e σ m z t).mode x = some i :=
      (sourceMode_iff e σ m t x i).2 hx
    rw [indicator_of_mem hx]
    by_cases hy : y ∈ offerSet D e σ z r t i
    · have hk : (x, y) ∈ keptRegion D e σ m z r t (some i) := fun h => h.2 hy
      rw [indicator_of_mem hk, indicator_of_mem hy]
      have hy' : i ∈ s.labels y := hy
      unfold rawRow
      simp only [hm]
      rw [Finset.sum_eq_single (some i)]
      · rw [match_probability D hy']
        rfl
      · intro v _ hv
        rw [active_other_probability D (s.orthogonal y) hy' hv, ENNReal.ofReal_zero, zero_mul]
      · simp
    · have hk : (x, y) ∉ keptRegion D e σ m z r t (some i) := fun h => h ⟨hx, hy⟩
      rw [indicator_of_notMem hk, indicator_of_notMem hy]
  · have hk : (x, y) ∈ keptRegion D e σ m z r t (some i) := fun h => hx h.1
    have hm : (witnessSender e σ m z t).mode x ≠ some i := fun h =>
      hx ((sourceMode_iff e σ m t x i).1 h)
    rw [indicator_of_mem hk, indicator_of_notMem hx]
    simp [rawRow, bornWeight, aliceState, hm]

private theorem posterior_split (σ t : ℝ) (y v : Signal d) :
    affineTrackAt σ t y v = affineTrackAt σ t y (baseAction σ t y) +
      ENNReal.ofReal (GeneralRate.backing σ t y * ‖v - baseAction σ t y‖ ^ 2) :=
  NSGain.affine_posterior σ t y v

private theorem receiver_mixture (D : SteeringData n N) (e : Fin N → Signal d) (σ : ℝ)
    (m z : Fin N → ℝ) (t : ℝ) (i : Fin N) (y : Signal d) :
    let u := baseAction σ t y
    let c := centers e σ z (observationScale t) i
    let v := (witnessReceiver D e σ m z t).action (some i) y
    let A := centralDensity D σ t i y
    let B := activeDensity D e σ m z t i y
    A * ‖v-u‖^2 + B * ‖v-c‖^2 = overlapFactor A B * ‖c-u‖^2 := by
  dsimp only
  have hb : baseAction σ t y = Posterior.gain (affineSlope σ t * σ) • y := by
    rw [ClassicalAchieve.baseAction, ClassicalAchieve.beta_eq_gain]
  simp only [hb]
  exact Receiver.twoPoint_tracking _ _ (centralDensity_nonneg D σ t i y)
    (activeDensity_nonneg D e σ m z t i y)

private theorem marginal_bound_eq (D : SteeringData n N) (e : Fin N → Signal d) (σ : ℝ)
    (m z : Fin N → ℝ) (r t : ℝ) (y : Signal d) :
    (∑ v : Outcome N, recProb D e σ z r t y v *
      affineTrackAt σ t y ((witnessReceiver D e σ m z t).action v y)) =
      affineTrackAt σ t y (baseAction σ t y) + ∑ i : Fin N,
        (offerSet D e σ z r t i).indicator (fun q => ENNReal.ofReal
          (centralDensity D σ t i q *
            ‖(witnessReceiver D e σ m z t).action (some i) q - baseAction σ t q‖ ^ 2)) y := by
  classical
  let b := witnessReceiver D e σ m z t
  let C (v : Outcome N) := ENNReal.ofReal (GeneralRate.backing σ t y * ‖b.action v y - baseAction σ t y‖ ^ 2)
  have h (v : Outcome N) : affineTrackAt σ t y (b.action v y) =
      affineTrackAt σ t y (baseAction σ t y) + C v := posterior_split σ t y (b.action v y)
  simp_rw [show (witnessReceiver D e σ m z t) = b from rfl, h, mul_add, Finset.sum_add_distrib]
  rw [← Finset.sum_mul, recProb_total, one_mul]
  congr 1
  rw [Fintype.sum_option]
  have hnone : b.action none y = baseAction σ t y := by
    rw [ClassicalAchieve.baseAction, ClassicalAchieve.beta_eq_gain]
    rfl
  have hC0 : C none = 0 := by simp [C, hnone]
  rw [hC0, mul_zero, zero_add]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : y ∈ offerSet D e σ z r t i
  · rw [indicator_of_mem hi, recProb, bobEffect_some, ite_eq_left
      (show i ∈ (witnessOffers D e σ z r t).labels y from hi)]
    change ENNReal.ofReal (offerWeight D i) *
      ENNReal.ofReal (GeneralRate.backing σ t y * ‖b.action (some i) y - baseAction σ t y‖ ^ 2) = _
    rw [← ENNReal.ofReal_mul (offer_nonneg D i), ← mul_assoc]
    rfl
  · rw [indicator_of_notMem hi, recProb, bobEffect_some, ite_eq_right
      (show i ∉ (witnessOffers D e σ z r t).labels y from hi)]
    simp

private theorem source_integrated_bound (D : SteeringData n N) (e : Fin N → Signal d) (σ : ℝ)
    (m z : Fin N → ℝ) (r t : ℝ) (y : Signal d) :
    (∫⁻ x, ∑ u : Outcome N, (keptRegion D e σ m z r t u).indicator
      (rawRow D e σ m z r t u) (x, y) ∂sourceLaw d σ) ≤
      affineTrackAt σ t y (baseAction σ t y) +
      ∑ i : Fin N, (offerSet D e σ z r t i).indicator (overlapIntegrand D e σ m z t i) y := by
  classical
  let b := witnessReceiver D e σ m z t
  let c := centers e σ z (observationScale t)
  let S := offerSet D e σ z r t
  let q (v : Outcome N) (x : Signal d) := recProb D e σ z r t y v *
    atom y (affineSlope σ t • x) (b.action v y)
  let j (i : Fin N) (x : Signal d) := (sourceCell e σ m t i).indicator (fun _ =>
    (S i).indicator (fun y' => ENNReal.ofReal (activationWeight D i) *
      atom y' (c i) (b.action (some i) y')) y) x
  have hp (x : Signal d) :
      (∑ u : Outcome N, (keptRegion D e σ m z r t u).indicator
        (rawRow D e σ m z r t u) (x, y)) ≤ (∑ v, q v x) + ∑ i, j i x := by
    rw [Fintype.sum_option]
    simp_rw [rawRow_some_kept]
    simp only [keptRegion, Set.compl_empty, Set.indicator_univ]
    exact add_le_add_left (rawRow_none_le D e σ m z r t x y) _
  refine (lintegral_mono hp).trans ?_
  have ha : Measurable (fun x : Signal d => affineSlope σ t • x) := by fun_prop
  have hh (v : Outcome N) : Measurable (fun x => atom y (affineSlope σ t • x) (b.action v y)) :=
    atom_measurable measurable_const ha measurable_const
  have hq (v : Outcome N) : Measurable (q v) := measurable_const.mul (hh v)
  have hj (i : Fin N) : Measurable (j i) := measurable_const.indicator (sourceCell_measurable e σ m t i)
  rw [lintegral_add_left (Finset.measurable_fun_sum _ (fun v _ => hq v)),
    lintegral_finsetSum _ (fun v _ => hq v), lintegral_finsetSum _ (fun i _ => hj i)]
  have hq' (v : Outcome N) : (∫⁻ x, q v x ∂sourceLaw d σ) =
      recProb D e σ z r t y v * affineTrackAt σ t y (b.action v y) :=
    lintegral_const_mul _ (hh v)
  simp_rw [hq']
  rw [marginal_bound_eq, add_assoc, ← Finset.sum_add_distrib]
  apply add_le_add_right
  apply Finset.sum_le_sum
  intro i _
  dsimp only [j]
  rw [lintegral_indicator_const (sourceCell_measurable e σ m t i)]
  by_cases hy : y ∈ S i
  · rw [indicator_of_mem hy, indicator_of_mem hy, indicator_of_mem hy]
    have hmass : sourceLaw d σ (sourceCell e σ m t i) = ENNReal.ofReal (assignedMass e σ m t i) :=
      (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
    have hB : ENNReal.ofReal (activeDensity D e σ m z t i y) =
        ENNReal.ofReal (activationWeight D i) * noiseLikelihood (y - c i) *
          ENNReal.ofReal (assignedMass e σ m t i) := by
      rw [activeDensity, ENNReal.ofReal_mul (mul_nonneg (activation_nonneg D i) (assignedMass_nonneg e σ m t i)),
        ENNReal.ofReal_mul (activation_nonneg D i), ENNReal.ofReal_toReal
          (show noiseLikelihood (y - centers e σ z (observationScale t) i) ≠ ⊤ from
            ENNReal.ofReal_ne_top)]
      ac_rfl
    have heq :
        ENNReal.ofReal (activationWeight D i) * atom y (c i) (b.action (some i) y) *
          sourceLaw d σ (sourceCell e σ m t i) =
        ENNReal.ofReal (activeDensity D e σ m z t i y * ‖b.action (some i) y - c i‖ ^ 2) := by
      rw [hmass, ENNReal.ofReal_mul (activeDensity_nonneg D e σ m z t i y), hB, atom,
        norm_sub_rev (b.action (some i) y)]
      ac_rfl
    rw [heq, ← ENNReal.ofReal_add (mul_nonneg (centralDensity_nonneg D σ t i y) (sq_nonneg _))
      (mul_nonneg (activeDensity_nonneg D e σ m z t i y) (sq_nonneg _))]
    exact le_of_eq (congrArg ENNReal.ofReal (receiver_mixture D e σ m z t i y))
  · have hy' : y ∉ offerSet D e σ z r t i := hy
    simp only [indicator_of_notMem hy, indicator_of_notMem hy', zero_mul, add_zero, le_refl]

/-- The physical retained branches cost at most the affine posterior risk
plus the square-completed crossover integrals on the offer sets. -/
theorem retainedTracking_le (D : SteeringData n N) (e : Fin N → Signal d) (σ : ℝ)
    (m z : Fin N → ℝ) (r t : ℝ) :
    retainedTracking D e σ m z r t ≤ affineTrack d σ t +
      ∑ i, offeredOverlap D e σ m z r t i := by
  have hk (u : Outcome N) : Measurable ((keptRegion D e σ m z r t u).indicator
      (rawRow D e σ m z r t u)) :=
    (rawRow_measurable D e σ m z r t u).indicator (keptRegion_measurable D e σ m z r t u)
  have hret : retainedTracking D e σ m z r t =
      ∫⁻ xy, ∑ u : Outcome N, (keptRegion D e σ m z r t u).indicator
        (rawRow D e σ m z r t u) xy ∂(sourceLaw d σ).prod volume := by
    unfold retainedTracking
    apply lintegral_congr
    intro xy
    apply Finset.sum_congr rfl
    intro u _
    cases u <;> rfl
  rw [hret]
  rw [lintegral_prod_symm _ (Finset.measurable_fun_sum _ (fun u _ => hk u)).aemeasurable]
  refine (lintegral_mono (source_integrated_bound D e σ m z r t)).trans_eq ?_
  have hb : Measurable (fun y : Signal d => affineTrackAt σ t y (baseAction σ t y)) := by
    unfold affineTrackAt
    exact (atom_measurable (y := fun xy : Signal d × Signal d => xy.2) measurable_snd
      (u := fun xy => affineSlope σ t • xy.1) (by fun_prop)
      ((ClassicalAchieve.baseAction_measurable σ t).comp measurable_snd)).lintegral_prod_left'
  rw [lintegral_add_left hb, lintegral_finsetSum _ (fun i _ =>
    (overlapIntegrand_measurable D e σ m z t i).indicator (offerSet_measurable D e σ z r t i))]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  exact lintegral_indicator (offerSet_measurable D e σ z r t i) _

#print axioms retainedTracking_le

end
end Journal.SteeringGain
