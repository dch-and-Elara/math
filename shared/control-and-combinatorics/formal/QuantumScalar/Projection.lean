import QuantumScalar.Uniform
import ModeEffort.Physical
import WindowProjection.Normalized

namespace Journal.QuantumScalar

open Journal.Gaussian Journal.Gaussian.Threshold
open Journal.Window Journal.WindowProjection
open Filter MeasureTheory Set
open scoped ENNReal Topology RealInnerProductSpace

noncomputable section

variable {d : ℕ}

/-- The actual source event associated to a set of physical projections. -/
def projectedEvent (e : Signal d) (B : Set ℝ) : Set (Signal d) :=
  {x | ⟪e, x⟫ ∈ B}

theorem projectedEvent_measurable (e : Signal d) {B : Set ℝ} (hB : MeasurableSet B) :
    MeasurableSet (projectedEvent e B) :=
  hB.preimage (longitudinal_measurable e)

theorem projectedBinUnion_measurable {ι : Type*} (e : Signal d) (J : Finset ι)
    (B : ι → Set ℝ) (hB : ∀ i ∈ J, MeasurableSet (B i)) :
    MeasurableSet (projectedEvent e (⋃ i ∈ J, B i)) :=
  projectedEvent_measurable e (MeasurableSet.biUnion (Finset.countable_toSet J) hB)

def modeWindow (σ ε t : ℝ) (e : Signal d) : Set (Signal d) :=
  let R := observationScale t
  crossoverWindow e (observationLevel σ R) (ε * R) (Real.log R)

/-- The real overlap of a virtual fixed centre on the actual observation
window, with the mass of the original measurable source event. -/
def sourceOverlap (σ ε t H : ℝ) (e : Signal d) (S : Set (Signal d)) : ℝ :=
  (modeOverlapOn ((sourceLaw d σ).real S) (H • e) (modeWindow σ ε t e)).toReal

theorem sourceOverlap_eq {σ ε t H m : ℝ} {e : Signal d} (he : ‖e‖ = 1)
    (hσ : 1 / 2 < σ) (hε : 0 ≤ ε) (ht : 0 < t) (ht₁ : t < 1) (hm : 0 ≤ m)
    {S : Set (Signal d)} (hmass : (sourceLaw d σ).real S = m * rareMassScale σ t) :
    let R := observationScale t
    sourceOverlap σ ε t H e S = (perpendicularMass e (Real.log R)).toReal *
      ((t * rareMassScale σ t / R ^ 2) * windowOverlap σ ε R m (modeShift σ R H)) := by
  let R := observationScale t
  let z := modeShift σ R H
  have hR : 0 < R := Real.sqrt_pos.mpr (mul_pos (by norm_num)
    (Real.log_pos ((lt_div_iff₀ ht).mpr (by simpa using ht₁))))
  have hP : 0 < rareMassScale σ t := div_pos (phi_pos _) hR
  have hval : 0 ≤ (t * rareMassScale σ t / R ^ 2) * windowOverlap σ ε R m z :=
    mul_nonneg (by positivity) (windowOverlap_nonneg hσ hR hm)
  have heq := modeOverlapOn_eq_windowOverlap_at_scale (σ := σ) (z := z) he hε ht ht₁ hm (Real.log R)
  change modeOverlapOn (m * rareMassScale σ t) (height σ R z • e) (modeWindow σ ε t e) =
    perpendicularMass e (Real.log R) *
      ENNReal.ofReal ((t * rareMassScale σ t / R ^ 2) * windowOverlap σ ε R m z) at heq
  rw [height_modeShift hR] at heq
  unfold sourceOverlap
  rw [hmass, heq, ENNReal.toReal_mul, ENNReal.toReal_ofReal hval]

/-- Finite-scale bound directly on a source event in the physical space.
The cost budget can be supplied by a separate allocation lemma. -/
theorem eventGain_le_finiteGain {σ ε t H h m β K : ℝ} (hσ : 1 / 2 < σ)
    (hε : 0 ≤ ε) (ht : 0 < t) (ht₁ : t < 1) (hm : 0 ≤ m)
    (hb : 0 < sourceLevel σ (observationScale t) / observationScale t) (hH : 0 ≤ H)
    {e : Signal d} (he : ‖e‖ = 1) {S : Set (Signal d)} (hS : MeasurableSet S)
    (hmass : (sourceLaw d σ).real S = m * rareMassScale σ t)
    (hcost : β * h ^ 2 * sourceOverlap σ ε t H e S ≤ K) :
    let R := observationScale t
    let w := effectivePenaltyWeight σ R (β * (perpendicularMass e (Real.log R)).toReal) h
    t * (∫ x in S, zeroGain (H • e) x ∂sourceLaw d σ) - K ≤
      (t * rareMassScale σ t) * finiteGain σ ε R m (modeShift σ R H) w := by
  let R := observationScale t
  let z := modeShift σ R H
  let w := effectivePenaltyWeight σ R (β * (perpendicularMass e (Real.log R)).toReal) h
  let Q := t * rareMassScale σ t
  have hR : 0 < R := Real.sqrt_pos.mpr (mul_pos (by norm_num)
    (Real.log_pos ((lt_div_iff₀ ht).mpr (by simpa using ht₁))))
  have hP : 0 < rareMassScale σ t := div_pos (phi_pos _) hR
  have ha : signalRadius σ ≠ 0 := by linarith [signalRadius_gt_two hσ]
  have hheight : 0 ≤ height σ R z := by rw [height_modeShift hR]; exact hH
  have hx := Journal.ModeEffort.normalized_mode_effort_le (by linarith : 0 < σ) hR hb hheight he hS hmass
  rw [height_modeShift hR] at hx
  change (∫ x in S, zeroGain (H • e) x ∂sourceLaw d σ) / rareMassScale σ t ≤ finiteEffort σ R m z at hx
  have heff : t * (∫ x in S, zeroGain (H • e) x ∂sourceLaw d σ) ≤ Q * finiteEffort σ R m z := by
    have h := mul_le_mul_of_nonneg_left ((div_le_iff₀ hP).mp hx) ht.le
    simpa only [Q, mul_assoc, mul_comm (finiteEffort σ R m z) (rareMassScale σ t)] using h
  have hpen : Q * (w * signalRadius σ ^ 2 * windowOverlap σ ε R m z) ≤ K := by
    refine le_trans (le_of_eq ?_) hcost
    rw [sourceOverlap_eq he hσ hε ht ht₁ hm hmass]
    unfold w effectivePenaltyWeight
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 ha), div_pow]
    unfold Q z R
    ring
  change _ ≤ Q * finiteGain σ ε R m z w
  unfold finiteGain
  rw [mul_sub]
  exact sub_le_sub heff hpen

private theorem eventually_perpendicular_ge (d : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ t in cheapLimit, ∀ e : Signal d, ‖e‖ = 1 →
      1 - δ ≤ (perpendicularMass e (Real.log (observationScale t))).toReal := by
  have hcover : (⋃ r : ℝ, Metric.closedBall (0 : Signal d) r) = univ := by
    apply Set.eq_univ_of_forall
    intro x
    exact mem_iUnion.mpr ⟨dist x 0, Metric.mem_closedBall.mpr le_rfl⟩
  have hball : Tendsto (fun r : ℝ => sourceLaw d 1 (Metric.closedBall (0 : Signal d) r))
      atTop (𝓝 1) := by
    simpa only [Function.comp_def, hcover, measure_univ] using
      tendsto_measure_iUnion_atTop (μ := sourceLaw d 1)
        (s := fun r : ℝ => Metric.closedBall (0 : Signal d) r)
        (fun _ _ h => Metric.closedBall_subset_closedBall h)
  have h := (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp
    (hball.comp (Real.tendsto_log_atTop.comp observationScale_tendsto))
  have hreal : Tendsto
      (fun t => (sourceLaw d 1 (Metric.closedBall (0 : Signal d) (Real.log (observationScale t)))).toReal)
      cheapLimit (𝓝 1) := by
    simpa only [Function.comp_def, ENNReal.toReal_one] using h
  filter_upwards [(tendsto_order.mp hreal).1 (1 - δ) (by linarith)] with t ht e he
  refine ht.le.trans (ENNReal.toReal_mono
    ((perpendicularMass_le_one e _).trans_lt ENNReal.one_lt_top).ne ?_)
  apply measure_mono
  intro y hy
  exact (transverse_norm_le he y).trans (by simpa only [Metric.mem_closedBall, dist_zero_right] using hy)

/-- Uniform bound using the original d-dimensional source and its exact
window overlap. A union of projected bins is a permissible event. -/
theorem eventually_eventGain_le {σ ε ω u : ℝ}
    (hσ : 1 / 2 < σ) (hε : 0 < ε) (hω : 0 < ω) (hω₁ : ω ≤ 1)
    (hu : weightedScalarMaximum σ ω < u) (d : ℕ) :
    ∃ δ > (0 : ℝ), δ < 1 ∧ ∀ᶠ t in cheapLimit,
      let R := observationScale t
      ∀ (e : Signal d) (S : Set (Signal d)) (H h m c K : ℝ),
        ‖e‖ = 1 → MeasurableSet S → |H / R - signalRadius σ| ≤ δ →
        |h / R - signalRadius σ| ≤ δ → Real.log m ≤ δ * R ^ 2 → |c - 1| ≤ δ →
        (sourceLaw d σ).real S = m * rareMassScale σ t →
        (ω * c) * h ^ 2 * sourceOverlap σ ε t H e S ≤ K →
        t * (∫ x in S, zeroGain (H • e) x ∂sourceLaw d σ) - K ≤
          u * t * rareMassScale σ t := by
  obtain ⟨Δ, hΔ, hΔ₁, hparam⟩ := eventually_scalar_comparison_at_heights hσ hε hω hω₁ hu
  let δ := Δ / 2
  have hδ : 0 < δ := half_pos hΔ
  have hδ₁ : δ < 1 := by dsimp [δ]; linarith only [hΔ₁]
  have hδΔ : δ ≤ Δ := by dsimp [δ]; linarith only [hΔ]
  refine ⟨δ, hδ, hδ₁, ?_⟩
  filter_upwards [hparam, eventually_perpendicular_ge d hδ] with t ht hperp
  obtain ⟨ht₀, ht₁, hR, hb, hs⟩ := ht
  dsimp only
  intro e S H h m c K he hS hH hh hlog hc hmass hcost
  let R := observationScale t
  let p := (perpendicularMass e (Real.log R)).toReal
  have hP : 0 < rareMassScale σ t := div_pos (phi_pos _) hR
  have hm : 0 ≤ m := by
    by_contra! hn
    have hneg := mul_neg_of_neg_of_pos hn hP
    linarith only [hneg, hmass, measureReal_nonneg (μ := sourceLaw d σ) (s := S)]
  have hc' := abs_le.mp hc
  have hcl : 1 - δ ≤ c := by linarith only [hc'.1]
  have hch : c ≤ 1 + δ := by linarith only [hc'.2]
  have hp : 1 - δ ≤ p := hperp e he
  have hp₀ : 0 ≤ p := ENNReal.toReal_nonneg
  have hp₁ : p ≤ 1 :=
    (ENNReal.toReal_mono ENNReal.one_ne_top (perpendicularMass_le_one e _)).trans_eq ENNReal.toReal_one
  have hprod : |c * p - 1| ≤ Δ := by
    have hlow := mul_le_mul hcl hp (sub_nonneg.mpr hδ₁.le) ((sub_nonneg.mpr hδ₁.le).trans hcl)
    have hhi : c * p ≤ 1 + δ := by
      simpa only [mul_one] using mul_le_mul hch hp₁ hp₀ (by positivity : 0 ≤ 1 + δ)
    apply abs_le.mpr
    dsimp [δ] at hlow hhi
    constructor
    · nlinarith only [hlow, sq_nonneg Δ]
    · linarith only [hhi, hΔ]
  obtain ⟨hH₀, _, _, hfin⟩ := hs H h m (c * p) hm (hH.trans hδΔ) (hh.trans hδΔ)
    (hlog.trans (mul_le_mul_of_nonneg_right hδΔ (sq_nonneg R))) hprod
  have hbound := eventGain_le_finiteGain hσ hε.le ht₀ ht₁ hm hb hH₀ he hS hmass hcost
  change _ ≤ (t * rareMassScale σ t) * finiteGain σ ε R m (modeShift σ R H)
    (effectivePenaltyWeight σ R (ω * c * p) h) at hbound
  rw [mul_assoc ω c p] at hbound
  refine hbound.trans ?_
  have h := mul_le_mul_of_nonneg_left hfin.le (mul_nonneg ht₀.le hP.le)
  convert h using 1
  ring

#print axioms sourceOverlap_eq
#print axioms eventually_eventGain_le

end
end Journal.QuantumScalar
