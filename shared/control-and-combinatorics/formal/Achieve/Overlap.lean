import Achieve.Profiles
import Mathlib.MeasureTheory.Integral.DominatedConvergence

namespace Journal.Gaussian.Achieve

open Filter MeasureTheory Set Threshold
open scoped Topology

noncomputable def overlapProfile (σ R β w m v z x : ℝ) : ℝ :=
  overlapFactor (referenceProfile σ R β v x) (rareDensity σ R (w * m) z x)

noncomputable def overlapLimit (σ β w m z x : ℝ) : ℝ :=
  overlapFactor (β * Real.exp (-crossoverSlope σ * x)) (w * m * phi 0 * Real.exp (x - z))

private theorem reference_prefactor_limit {ι : Type*} {l : Filter ι} {v : ι → ℝ}
    (β : ℝ) (hv : Tendsto v l (𝓝 0)) :
    Tendsto (fun i => β / Real.sqrt (1 + v i)) l (𝓝 β) := by
  have hq := hv.const_add (1 : ℝ)
  rw [add_zero] at hq
  have hs := hq.sqrt
  rw [Real.sqrt_one] at hs
  have h := tendsto_const_nhds.div hs (a := β) one_ne_zero
  rw [div_one] at h
  exact h.congr fun _ => rfl

private theorem reference_quadratic_limit {ι : Type*} {l : Filter ι} {R v : ι → ℝ}
    (hR : Tendsto R l atTop) (hv : Tendsto v l (𝓝 0)) (x : ℝ) :
    Tendsto (fun i => x ^ 2 / (2 * R i ^ 2 * (1 + v i))) l (𝓝 0) := by
  have hq := hv.const_add (1 : ℝ)
  rw [add_zero] at hq
  have hinv := (tendsto_inv_atTop_zero (𝕜 := ℝ)).comp hR
  have h := (((hinv.pow 2).const_mul (x ^ 2 / 2))).div hq one_ne_zero
  simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, zero_div] at h
  apply h.congr
  intro i
  simp only [Function.comp_def, Pi.div_apply, div_eq_mul_inv, mul_inv_rev, ← inv_pow]
  ring

theorem referenceProfile_pointwise {ι : Type*} {l : Filter ι} {R v : ι → ℝ} {σ β : ℝ}
    (hσ : 1 / 2 < σ) (hR : Tendsto R l atTop) (hvar : Tendsto (fun i => R i ^ 2 * v i) l (𝓝 0))
    (x : ℝ) : Tendsto (fun i => referenceProfile σ (R i) β (v i) x) l
      (𝓝 (β * Real.exp (-crossoverSlope σ * x))) := by
  have hv := variance_tendsto_zero hR hvar
  have hint := referenceIntercept_tendsto σ hR hvar
  have hsl := (referenceSlope_tendsto σ hR hv).mul_const x
  have hquad := reference_quadratic_limit hR hv x
  have he := (hint.sub hsl).sub hquad
  simp only [sub_zero, zero_sub] at he
  have h := (reference_prefactor_limit β hv).mul ((Real.continuous_exp.tendsto _).comp he)
  rw [← neg_mul] at h
  apply h.congr'
  have hq := hv.const_add (1 : ℝ)
  rw [add_zero] at hq
  filter_upwards [hR.eventually (eventually_gt_atTop (0 : ℝ)), (tendsto_order.mp hq).1 0 zero_lt_one] with i hRi hqi
  exact (referenceProfile_eq hσ hRi hqi x).symm

theorem activeProfile_pointwise {ι : Type*} {l : Filter ι} {R mass : ι → ℝ} {σ w m : ℝ}
    (hσ : 1 / 2 < σ) (hR : Tendsto R l atTop) (hmass : Tendsto mass l (𝓝 m)) (z x : ℝ) :
    Tendsto (fun i => rareDensity σ (R i) (w * mass i) z x) l
      (𝓝 (w * m * phi 0 * Real.exp (x - z))) := by
  have hε := (rareError_tendsto hR z x).const_add (x - z)
  rw [add_zero] at hε
  have h := ((hmass.const_mul w).mul_const (phi 0)).mul ((Real.continuous_exp.tendsto _).comp hε)
  apply h.congr'
  filter_upwards [hR.eventually (eventually_gt_atTop (0 : ℝ))] with i hRi
  exact (rareDensity_eq hσ hRi (w * mass i) z x).symm

private theorem referenceProfile_pos {σ R β v : ℝ} (hβ : 0 < β) (hR : 0 < R)
    (hv : 0 < 1 + v) (x : ℝ) : 0 < referenceProfile σ R β v x := by
  have hP : 0 < sourceMass σ R := div_pos (phi_pos _) hR
  have ht : 0 < tariff R := Real.exp_pos _
  exact mul_pos (div_pos hR (mul_pos ht hP))
    (mul_pos (mul_pos hβ (inv_pos.mpr (Real.sqrt_pos.mpr hv))) (phi_pos _))

private theorem overlapProfile_continuous {σ R β w m v z : ℝ}
    (hσ : 1 / 2 < σ) (hR : 0 < R) (hβ : 0 < β) (hwm : 0 < w * m) (hv : 0 < 1 + v) :
    Continuous (overlapProfile σ R β w m v z) := by
  change Continuous (fun x => overlapFactor (referenceProfile σ R β v x) (rareDensity σ R (w * m) z x))
  have hA : Continuous (referenceProfile σ R β v) := by
    have he := funext (referenceProfile_eq (β := β) hσ hR hv)
    rw [he]
    fun_prop
  have hB : Continuous (rareDensity σ R (w * m) z) := by
    rw [funext (rareDensity_eq hσ hR (w * m) z)]
    unfold rareError
    fun_prop
  apply continuous_overlap hA hB
  intro x
  exact add_pos (referenceProfile_pos hβ hR hv x)
    (by rw [rareDensity_eq hσ hR]; exact mul_pos (mul_pos hwm (phi_pos _)) (Real.exp_pos _))

theorem overlapProfile_integral_tendsto {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {R mass v : ι → ℝ} {σ β w m : ℝ} (hσ : 1 / 2 < σ) (hβ : 0 < β) (hw : 0 < w) (hm : 0 < m)
    (hR : Tendsto R l atTop) (hmass : Tendsto mass l (𝓝 m))
    (hv : Tendsto (fun i => R i ^ 2 * v i) l (𝓝 0)) (z : ℝ) :
    Tendsto (fun i => ∫ x, overlapProfile σ (R i) β w (mass i) (v i) z x) l
      (𝓝 (∫ x, overlapLimit σ β w m z x)) := by
  let c := crossoverSlope σ
  have hc : 0 < c := by dsimp [c, crossoverSlope]; linarith [signalRadius_gt_two hσ]
  let p := w * (m + 1) * phi 0 * Real.exp (-z)
  let q := (2 * β) * Real.exp 1
  let bound := fun x : ℝ => if x ≤ 0 then p * Real.exp x else q * Real.exp (-(c / 2) * x)
  have hbound : Integrable bound := by
    rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ)), integrableOn_union]
    constructor
    · refine IntegrableOn.congr_fun ((integrableOn_exp_Iic 0).const_mul p) ?_ measurableSet_Iic
      intro x hx
      exact (ite_eq_left hx).symm
    · refine IntegrableOn.congr_fun ((integrableOn_exp_mul_Ioi (show -(c / 2) < 0 by linarith) 0).const_mul q) ?_ measurableSet_Ioi
      intro x hx
      exact (ite_eq_right (not_le_of_gt hx)).symm
  have hv₀ := variance_tendsto_zero hR hv
  have hq := hv₀.const_add (1 : ℝ)
  rw [add_zero] at hq
  have hRpos := hR.eventually (eventually_gt_atTop (0 : ℝ))
  have hqpos := (tendsto_order.mp hq).1 0 zero_lt_one
  have hmpos := (tendsto_order.mp hmass).1 0 hm
  have hmlt := (tendsto_order.mp hmass).2 (m + 1) (by linarith)
  have hsl := (tendsto_order.mp (referenceSlope_tendsto σ hR hv₀)).1 (c / 2) (by linarith)
  have hi := (tendsto_order.mp (referenceIntercept_tendsto σ hR hv)).2 1 zero_lt_one
  have hpre := (tendsto_order.mp (reference_prefactor_limit β hv₀)).2 (2 * β) (by linarith)
  refine tendsto_integral_filter_of_dominated_convergence bound ?_ ?_ hbound ?_
  · filter_upwards [hRpos, hqpos, hmpos] with i hRi hqi hmi
    exact (overlapProfile_continuous hσ hRi hβ (mul_pos hw hmi) hqi).aestronglyMeasurable
  · filter_upwards [hRpos, hqpos, hmpos, hmlt, hsl, hi, hpre] with i hRi hqi hmi hmi' hsi hii hpi
    refine ae_of_all _ fun x => ?_
    have hA := referenceProfile_pos (σ := σ) hβ hRi hqi x
    have hB : 0 < rareDensity σ (R i) (w * mass i) z x := by
      rw [rareDensity_eq hσ hRi]
      exact mul_pos (mul_pos (mul_pos hw hmi) (phi_pos _)) (Real.exp_pos _)
    unfold overlapProfile
    rw [Real.norm_of_nonneg (overlapFactor_pos hA hB).le]
    by_cases hx : x ≤ 0
    · refine (overlapFactor_le_right hA hB).trans ?_
      rw [rareDensity_eq hσ hRi]
      change _ ≤ if x ≤ 0 then p * Real.exp x else _
      rw [ite_eq_left hx]
      have he : rareError (R i) z x ≤ 0 := by
        unfold rareError
        exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
      have hs := Real.exp_le_exp.mpr (show x - z + rareError (R i) z x ≤ x - z by linarith)
      calc
        _ ≤ w * (m + 1) * phi 0 * Real.exp (x - z) :=
          mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmi'.le hw.le) (phi_pos _).le)
            hs (Real.exp_pos _).le (mul_pos (mul_pos hw (by linarith)) (phi_pos _)).le
        _ = _ := by rw [sub_eq_add_neg, Real.exp_add]; dsimp [p]; ring
    · refine (overlapFactor_le_left hA hB).trans ?_
      rw [referenceProfile_eq hσ hRi hqi]
      change _ ≤ if x ≤ 0 then _ else q * Real.exp (-(c / 2) * x)
      rw [ite_eq_right hx]
      have hs := mul_le_mul_of_nonneg_right hsi.le (le_of_not_ge hx)
      have hsq : 0 ≤ x ^ 2 / (2 * R i ^ 2 * (1 + v i)) := by positivity
      have hexp : referenceIntercept σ (R i) (v i) - referenceSlope σ (R i) (v i) * x -
          x ^ 2 / (2 * R i ^ 2 * (1 + v i)) ≤ 1 + -(c / 2) * x := by
        linarith only [hs, hsq, hii]
      have he := Real.exp_le_exp.mpr hexp
      calc
        _ ≤ (2 * β) * Real.exp (1 + -(c / 2) * x) := mul_le_mul hpi.le he (Real.exp_pos _).le (by positivity)
        _ = _ := by rw [Real.exp_add]; dsimp [q]; ring
  · refine ae_of_all _ fun x => ?_
    have ha := referenceProfile_pointwise (β := β) hσ hR hv x
    have hb := activeProfile_pointwise (w := w) hσ hR hmass z x
    have hpos : 0 < β * Real.exp (-crossoverSlope σ * x) + w * m * phi 0 * Real.exp (x - z) :=
      add_pos (mul_pos hβ (Real.exp_pos _)) (mul_pos (mul_pos (mul_pos hw hm) (phi_pos _)) (Real.exp_pos _))
    exact ((ha.mul hb).div (ha.add hb) hpos.ne').congr fun _ => rfl

end Journal.Gaussian.Achieve
