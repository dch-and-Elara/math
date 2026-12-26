import Replacement.Effort
import Mathlib.Analysis.Asymptotics.Lemmas

namespace Journal.Replacement

open Gaussian Gaussian.Threshold MeasureTheory Set Filter Asymptotics
open scoped BigOperators Topology

noncomputable section

variable {d : ℕ}

private theorem eventually_positive_scale :
    ∀ᶠ t in cheapLimit, 0 < t ∧ t < 1 ∧ 0 < observationScale t := by
  have hp : ∀ᶠ t in cheapLimit, 0 < t ∧ t < 1 :=
    eventually_cheapLimit_iff.mpr ⟨1, zero_lt_one, fun _ ht ht1 => ⟨ht, ht1⟩⟩
  filter_upwards [hp, observationScale_tendsto.eventually (eventually_gt_atTop (0 : ℝ))] with t ht hR
  exact ⟨ht.1, ht.2, hR⟩

/-- The logarithmic observation scale is negligible against every positive
power of the cheap-control tariff. -/
theorem observationScale_mul_rpow_tendsto {γ : ℝ} (hγ : 0 < γ) :
    Tendsto (fun t => observationScale t * t ^ γ) cheapLimit (𝓝 0) := by
  have hexp := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (γ / 2) (by positivity)).comp
    observationScale_tendsto
  simp only [Function.comp_def, Real.rpow_one] at hexp
  refine squeeze_zero' ?_ ?_ hexp
  · filter_upwards [eventually_positive_scale] with t ht
    exact mul_nonneg ht.2.2.le (Real.rpow_nonneg ht.1.le _)
  · filter_upwards [eventually_positive_scale,
      observationScale_tendsto.eventually (eventually_ge_atTop (1 : ℝ))] with t ht hR
    let R := observationScale t
    have he : t ^ γ = Real.exp (-(γ / 2) * R ^ 2) := by
      rw [← tariff_observationScale ht.1 ht.2.1.le, tariff, ← Real.exp_mul]
      congr 1
      ring
    have hsq : R ≤ R ^ 2 := by
      change 1 ≤ R at hR
      nlinarith [mul_nonneg (show 0 ≤ R by linarith) (sub_nonneg.mpr hR)]
    change R * t ^ γ ≤ R * Real.exp (-(γ / 2) * R)
    rw [he]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left hsq (by linarith))) ht.2.2.le

/-- The absolute replacement errors sum to a negligible quantity after
normalizing by `t * P`. The number of components need not be fixed. -/
theorem sum_abs_effortGain_sub_tendsto {ι : Type*} (σ : ℝ)
    (p : ℝ → DeterministicPolicy d) (I : ℝ → Finset ι) (S : ℝ → ι → Set (Signal d))
    (c : ℝ → ι → Signal d) (q : ℝ → ℝ) {M ζ η : ℝ}
    (hM : 0 ≤ M) (hη : 0 ≤ η) (hgap : η < ζ)
    (hS : ∀ᶠ t in cheapLimit, ∀ i ∈ I t, MeasurableSet (S t i))
    (hb : ∀ᶠ t in cheapLimit, ∀ i ∈ I t, ∀ x ∈ S t i,
      ‖x‖ ≤ M * observationScale t ∧ ‖(p t).sender x‖ ≤ M * observationScale t ∧
        ‖(p t).sender x - c t i‖ ≤ t ^ ζ)
    (hmass : ∀ᶠ t in cheapLimit, (∑ i ∈ I t, (sourceLaw d σ).real (S t i)) ≤ q t)
    (hq : ∀ᶠ t in cheapLimit, q t ≤ rareMassScale σ t * t ^ (-η)) :
    Tendsto (fun t => (∑ i ∈ I t,
      |effortGain σ t (p t).sender (S t i) - effortGain σ t (fun _ => c t i) (S t i)|) /
      (t * rareMassScale σ t)) cheapLimit (𝓝 0) := by
  have hlim := (observationScale_mul_rpow_tendsto (sub_pos.mpr hgap)).const_mul (4 * M + 1)
  rw [mul_zero] at hlim
  refine squeeze_zero' ?_ ?_ hlim
  · filter_upwards [eventually_positive_scale] with t ht
    have hP : 0 < rareMassScale σ t := by
      rw [← sourceMass_eq]
      exact sourceMass_pos σ ht.2.2
    exact div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (mul_nonneg ht.1.le hP.le)
  · filter_upwards [eventually_positive_scale,
      observationScale_tendsto.eventually (eventually_ge_atTop (1 : ℝ)),
      hS, hb, hmass, hq] with t ht hR hsets hbounds hmass' hq'
    let R := observationScale t
    let P := rareMassScale σ t
    let D := t ^ ζ
    have hR' : 0 ≤ R := ht.2.2.le
    have hP : 0 < P := by
      change 0 < rareMassScale σ t
      rw [← sourceMass_eq]
      exact sourceMass_pos σ ht.2.2
    have hD : 0 ≤ D := Real.rpow_nonneg ht.1.le _
    have hD₁ : D ≤ 1 := Real.rpow_le_one ht.1.le ht.2.1.le (hη.trans hgap.le)
    have hcoeff : 4 * (M * R) + D ≤ (4 * M + 1) * R := by
      change 1 ≤ R at hR
      linarith
    have hbound := sum_abs_effortGain_sub_le σ (p t) ht.1.le (I t) (S t) (c t) hsets hbounds
    have hmass₀ : 0 ≤ P * t ^ (-η) := mul_nonneg hP.le (Real.rpow_nonneg ht.1.le _)
    have hbase : 0 ≤ t * (4 * (M * R) + D) * D :=
      mul_nonneg (mul_nonneg ht.1.le (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg hM hR')) hD)) hD
    have hbase' : t * (4 * (M * R) + D) * D ≤ t * ((4 * M + 1) * R) * D :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcoeff ht.1.le) hD
    change (∑ i ∈ I t,
      |effortGain σ t (p t).sender (S t i) - effortGain σ t (fun _ => c t i) (S t i)|) /
        (t * P) ≤ (4 * M + 1) * (R * t ^ (ζ - η))
    calc
      _ ≤ (t * ((4 * M + 1) * R) * D * (P * t ^ (-η))) / (t * P) := by
        apply div_le_div_of_nonneg_right _ (mul_nonneg ht.1.le hP.le)
        exact hbound.trans ((mul_le_mul_of_nonneg_left (hmass'.trans hq') hbase).trans
          (mul_le_mul_of_nonneg_right hbase' hmass₀))
      _ = (4 * M + 1) * (R * t ^ (ζ - η)) := by
        have hpw : D * t ^ (-η) = t ^ (ζ - η) := by
          unfold D
          rw [← Real.rpow_add ht.1, sub_eq_add_neg]
        rw [← hpw]
        field_simp [ht.1.ne', hP.ne']

/-- The error in the sum of the signed effort gains is `o(t * P)`. -/
theorem sum_effortGain_sub_isLittleO {ι : Type*} (σ : ℝ)
    (p : ℝ → DeterministicPolicy d) (I : ℝ → Finset ι) (S : ℝ → ι → Set (Signal d))
    (c : ℝ → ι → Signal d) (q : ℝ → ℝ) {M ζ η : ℝ}
    (hM : 0 ≤ M) (hη : 0 ≤ η) (hgap : η < ζ)
    (hS : ∀ᶠ t in cheapLimit, ∀ i ∈ I t, MeasurableSet (S t i))
    (hb : ∀ᶠ t in cheapLimit, ∀ i ∈ I t, ∀ x ∈ S t i,
      ‖x‖ ≤ M * observationScale t ∧ ‖(p t).sender x‖ ≤ M * observationScale t ∧
        ‖(p t).sender x - c t i‖ ≤ t ^ ζ)
    (hmass : ∀ᶠ t in cheapLimit, (∑ i ∈ I t, (sourceLaw d σ).real (S t i)) ≤ q t)
    (hq : ∀ᶠ t in cheapLimit, q t ≤ rareMassScale σ t * t ^ (-η)) :
    (fun t => (∑ i ∈ I t, effortGain σ t (p t).sender (S t i)) -
      ∑ i ∈ I t, effortGain σ t (fun _ => c t i) (S t i)) =o[cheapLimit]
        (fun t => t * rareMassScale σ t) := by
  have hp : ∀ᶠ t in cheapLimit, 0 < t * rareMassScale σ t :=
    eventually_positive_scale.mono fun t ht => mul_pos ht.1 (by
      rw [← sourceMass_eq]
      exact sourceMass_pos σ ht.2.2)
  apply (isLittleO_iff_tendsto' (hp.mono fun _ h hz => (h.ne' hz).elim)).mpr
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    (sum_abs_effortGain_sub_tendsto σ p I S c q hM hη hgap hS hb hmass hq)
  filter_upwards [hp] with t ht
  rw [norm_div, Real.norm_eq_abs, Real.norm_eq_abs (t * rareMassScale σ t), abs_of_pos ht,
    ← Finset.sum_sub_distrib]
  exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) ht.le

/-- Single-component form with just the mass of the given source subset. -/
theorem effortGain_sub_isLittleO (σ : ℝ) (p : ℝ → DeterministicPolicy d)
    (S : ℝ → Set (Signal d)) (c : ℝ → Signal d) (q : ℝ → ℝ) {M ζ η : ℝ}
    (hM : 0 ≤ M) (hη : 0 ≤ η) (hgap : η < ζ)
    (hS : ∀ᶠ t in cheapLimit, MeasurableSet (S t))
    (hb : ∀ᶠ t in cheapLimit, ∀ x ∈ S t,
      ‖x‖ ≤ M * observationScale t ∧ ‖(p t).sender x‖ ≤ M * observationScale t ∧
        ‖(p t).sender x - c t‖ ≤ t ^ ζ)
    (hmass : ∀ᶠ t in cheapLimit, (sourceLaw d σ).real (S t) ≤ q t)
    (hq : ∀ᶠ t in cheapLimit, q t ≤ rareMassScale σ t * t ^ (-η)) :
    (fun t => effortGain σ t (p t).sender (S t) - effortGain σ t (fun _ => c t) (S t))
      =o[cheapLimit] (fun t => t * rareMassScale σ t) := by
  simpa using sum_effortGain_sub_isLittleO σ p (fun _ => ({()} : Finset Unit))
    (fun t _ => S t) (fun t _ => c t) q hM hη hgap
    (hS.mono fun _ h _ _ => h) (hb.mono fun _ h _ _ => h) (by simpa using hmass) hq

/-- Apply the sum estimate to the actual retained sets from Concentration.
The original disjoint components need only have their union mass below `q`. -/
theorem sum_effortGain_sub_mean_isLittleO {ι : Type*} (σ : ℝ)
    (p : ℝ → DeterministicPolicy d) (I : ℝ → Finset ι) (S : ℝ → ι → Set (Signal d))
    (q : ℝ → ℝ) {M ζ η : ℝ} (hM : 0 ≤ M) (hη : 0 ≤ η) (hgap : η < ζ)
    (hS : ∀ᶠ t in cheapLimit, ∀ i ∈ I t, MeasurableSet (S t i))
    (hd : ∀ᶠ t in cheapLimit, (↑(I t) : Set ι).PairwiseDisjoint (S t))
    (hb : ∀ᶠ t in cheapLimit, ∀ i ∈ I t, ∀ x ∈ S t i,
      ‖x‖ ≤ M * observationScale t ∧ ‖(p t).sender x‖ ≤ M * observationScale t)
    (hmass : ∀ᶠ t in cheapLimit, (sourceLaw d σ).real (⋃ i ∈ I t, S t i) ≤ q t)
    (hq : ∀ᶠ t in cheapLimit, q t ≤ rareMassScale σ t * t ^ (-η)) :
    let T := fun t i => S t i \ Concentration.farSource σ (p t) (S t i) (t ^ ζ)
    let c := fun t i => Concentration.mean (Concentration.signalMeasure σ (p t) (S t i))
    (fun t => (∑ i ∈ I t, effortGain σ t (p t).sender (T t i)) -
      ∑ i ∈ I t, effortGain σ t (fun _ => c t i) (T t i))
      =o[cheapLimit] (fun t => t * rareMassScale σ t) := by
  intro T c
  refine sum_effortGain_sub_isLittleO σ p I T c q hM hη hgap ?_ ?_ ?_ hq
  · filter_upwards [hS] with t hset
    exact fun i hi => (hset i hi).diff (Concentration.farSource_measurable (hset i hi) _)
  · filter_upwards [hb] with t hbound
    intro i hi x hx
    exact ⟨(hbound i hi x hx.1).1, (hbound i hi x hx.1).2, Concentration.retained_dist_le hx⟩
  · filter_upwards [hS, hd, hmass] with t hset hdis htotal
    have hu := measureReal_biUnion_finset (μ := sourceLaw d σ) hdis hset
    rw [hu] at htotal
    exact (Finset.sum_le_sum fun i _ => measureReal_mono
      (show T t i ⊆ S t i from sdiff_subset) (measure_ne_top _ _)).trans htotal

end

end Journal.Replacement
