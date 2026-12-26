import Threshold.Profiles
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

namespace Journal.Gaussian.Threshold

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

noncomputable def upperGaussianTail (u : ℝ) : ℝ := ∫ x in Ioi u, phi x

theorem upperGaussianTail_antitone : Antitone upperGaussianTail := by
  intro u v huv
  exact setIntegral_mono_set (integrable_gaussianPDFReal 0 1).integrableOn
    (ae_of_all _ fun x => (phi_pos x).le) (Ioi_subset_Ioi huv).eventuallySubset

theorem integral_Ioi_add_left (f : ℝ → ℝ) (u d : ℝ) :
    (∫ x in Ioi u, f (d + x)) = ∫ x in Ioi (d + u), f x := by
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
    ← integral_add_left_eq_self (μ := volume) ((Ioi (d + u)).indicator f) d]
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  change (Ioi u).indicator (fun y => f (d + y)) x = (Ioi (d + u)).indicator f (d + x)
  by_cases hx : u < x
  · rw [indicator_of_mem (show x ∈ Ioi u from hx),
      indicator_of_mem (show d + x ∈ Ioi (d + u) by change d + u < d + x; linarith)]
  · rw [indicator_of_notMem (show x ∉ Ioi u from hx),
      indicator_of_notMem (show d + x ∉ Ioi (d + u) by intro h; exact hx (by linarith [show d + u < d + x from h]))]

theorem upperGaussianTail_normalized {σ R : ℝ} (hR : 0 < R) (s : ℝ) :
    upperGaussianTail (sourceLevel σ R + s / R) / sourceMass σ R =
      ∫ x in Ioi s, sourceDensity σ R x := by
  let U := sourceLevel σ R
  have h := integral_comp_mul_right_Ioi (fun x => phi (U + x)) s (inv_pos.mpr hR)
  simp only [← div_eq_mul_inv, inv_inv, smul_eq_mul] at h
  rw [integral_Ioi_add_left] at h
  change (∫ x in Ioi (U + s / R), phi x) / (phi U / R) =
    ∫ x in Ioi s, phi (U + x / R) / phi U
  simp_rw [div_eq_mul_inv (phi (U + _ / R)) (phi U)]
  rw [integral_mul_const, h]
  field_simp [hR.ne', (phi_pos U).ne']

theorem upperGaussianTail_normalized_le {σ R : ℝ} (hR : 0 < R) (hb : 0 < sourceLevel σ R / R)
    (s : ℝ) : upperGaussianTail (sourceLevel σ R + s / R) / sourceMass σ R ≤
      Real.exp (-(sourceLevel σ R / R) * s) / (sourceLevel σ R / R) := by
  let b := sourceLevel σ R / R
  have hi := integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hb) s
  have hf : Continuous (sourceDensity σ R) := by
    have he : sourceDensity σ R = fun x => Real.exp (-b * x - x ^ 2 / (2 * R ^ 2)) :=
      funext (sourceDensity_eq hR)
    rw [he]; fun_prop
  have hfi : IntegrableOn (sourceDensity σ R) (Ioi s) :=
    hi.mono' hf.aestronglyMeasurable (ae_of_all _ fun x => by
      have hp : 0 ≤ sourceDensity σ R x := by rw [sourceDensity_eq hR]; positivity
      rw [Real.norm_of_nonneg hp]
      exact sourceDensity_le hR x)
  rw [upperGaussianTail_normalized hR]
  calc
    _ ≤ ∫ x in Ioi s, Real.exp (-b * x) := setIntegral_mono_on hfi hi measurableSet_Ioi
      (fun x _ => sourceDensity_le hR x)
    _ = _ := by rw [integral_exp_mul_Ioi (neg_lt_zero.mpr hb)]; ring

theorem sourceDensity_tendsto (σ x : ℝ) : Tendsto (fun R => sourceDensity σ R x) atTop
    (𝓝 (Real.exp (-rareSlope σ * x))) := by
  have h₁ := ((sourceLevel_div_tendsto σ).neg.mul_const x)
  have h₂ : Tendsto (fun R : ℝ => x ^ 2 / (2 * R ^ 2)) atTop (𝓝 0) := by
    have hh := (tendsto_inv_atTop_zero (𝕜 := ℝ)).pow 2
    have hc := hh.const_mul (x ^ 2 / 2)
    have hc' : Tendsto (fun R : ℝ => x ^ 2 / 2 * R⁻¹ ^ 2) atTop (𝓝 0) :=
      by simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero] using hc
    apply hc'.congr
    intro R
    simp only [div_eq_mul_inv, mul_inv_rev, inv_pow]
    ring
  have ht := (h₁.sub h₂).exp
  simp only [sub_zero, ← Real.exp_eq_exp_ℝ] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  exact (sourceDensity_eq hR x).symm

theorem upperGaussianTail_threshold_limit {σ : ℝ} (hσ : 1 / 2 < σ) (s : ℝ) :
    Tendsto (fun R => upperGaussianTail (sourceLevel σ R + s / R) / sourceMass σ R) atTop
      (𝓝 (Real.exp (-rareSlope σ * s) / rareSlope σ)) := by
  let b := rareSlope σ
  have hb : 0 < b := rareSlope_pos hσ
  let dominant := fun x : ℝ => Real.exp (2 * b * |s|) * Real.exp (-(b / 2) * x)
  have hinteg : IntegrableOn dominant (Ioi s) :=
    (integrableOn_exp_mul_Ioi (show -(b / 2) < 0 by linarith) s).const_mul _
  have hlim : Tendsto (fun R => ∫ x in Ioi s, sourceDensity σ R x) atTop
      (𝓝 (∫ x in Ioi s, Real.exp (-b * x))) := by
    apply tendsto_integral_filter_of_dominated_convergence dominant _ _ hinteg
      (ae_of_all _ (sourceDensity_tendsto σ))
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
      exact (by fun_prop : Continuous (fun x : ℝ => Real.exp (-(sourceLevel σ R / R) * x -
        x ^ 2 / (2 * R ^ 2)))).aestronglyMeasurable.congr (ae_of_all _ fun x => (sourceDensity_eq hR x).symm)
    · have hlo := (tendsto_order.mp (sourceLevel_div_tendsto σ)).1 (b / 2) (by linarith)
      have hhi := (tendsto_order.mp (sourceLevel_div_tendsto σ)).2 (2 * b) (by linarith)
      filter_upwards [eventually_gt_atTop (0 : ℝ), hlo, hhi] with R hR hlo hhi
      refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun x hx => ?_)
      have hp : 0 ≤ sourceDensity σ R x := by rw [sourceDensity_eq hR]; positivity
      rw [Real.norm_of_nonneg hp]
      apply (sourceDensity_le hR x).trans
      dsimp only [dominant]
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hx' : 0 ≤ x + |s| := by linarith [show s < x from hx, neg_abs_le s]
      have hprod := mul_nonneg (sub_nonneg.mpr hlo.le) hx'
      have hcoef := mul_le_mul_of_nonneg_right (show sourceLevel σ R / R - b / 2 ≤ 2 * b by linarith) (abs_nonneg s)
      linarith only [hprod, hcoef]
  rw [integral_exp_mul_Ioi (show -b < 0 by linarith)] at hlim
  have hvalue : -Real.exp (-b * s) / -b = Real.exp (-b * s) / b := by ring
  rw [hvalue] at hlim
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  exact (upperGaussianTail_normalized hR s).symm

theorem upperGaussianTail_cheapLimit {σ : ℝ} (hσ : 1 / 2 < σ) (s : ℝ) :
    Tendsto (fun t => upperGaussianTail (sourceThreshold σ t + s / observationScale t) / rareMassScale σ t)
      cheapLimit (𝓝 (Real.exp (-rareSlope σ * s) / rareSlope σ)) :=
  (upperGaussianTail_threshold_limit hσ s).comp observationScale_tendsto

theorem upperGaussianTail_quantile_limit {σ m : ℝ} (hσ : 1 / 2 < σ) (hm : 0 < m) (s : ℝ → ℝ)
    (hprob : Tendsto (fun R => upperGaussianTail (sourceLevel σ R + s R / R) / sourceMass σ R)
      atTop (𝓝 m)) :
    Tendsto s atTop (𝓝 (-Real.log (rareSlope σ * m) / rareSlope σ)) := by
  let b := rareSlope σ
  let q := -Real.log (b * m) / b
  have hb : 0 < b := rareSlope_pos hσ
  have he : Real.exp (-b * q) / b = m := by
    rw [show -b * q = Real.log (b * m) by dsimp [q]; field_simp, Real.exp_log (mul_pos hb hm)]
    field_simp
  have mono (R : ℝ) (hR : 0 < R) : Antitone (fun x => upperGaussianTail (sourceLevel σ R + x / R) / sourceMass σ R) :=
    fun x y hxy => div_le_div_of_nonneg_right
      (upperGaussianTail_antitone (add_le_add_right (div_le_div_of_nonneg_right hxy hR.le) _))
      (div_nonneg (phi_pos _).le hR.le)
  have hdec : StrictAnti (fun x : ℝ => Real.exp (-b * x) / b) := fun x y hxy =>
    (div_lt_div_iff_of_pos_right hb).mpr (Real.exp_lt_exp.mpr (mul_lt_mul_of_neg_left hxy (by linarith)))
  apply tendsto_order.mpr
  constructor
  · intro r hr
    have hp : m < Real.exp (-b * r) / b := he ▸ hdec hr
    obtain ⟨p, hmp, hpr⟩ := exists_between hp
    have hr' := (tendsto_order.mp (upperGaussianTail_threshold_limit hσ r)).1 p hpr
    have hm' := (tendsto_order.mp hprob).2 p hmp
    filter_upwards [eventually_gt_atTop (0 : ℝ), hr', hm'] with R hR h₁ h₂
    exact lt_of_not_ge fun hs => (not_lt_of_ge (mono R hR hs)) (h₂.trans h₁)
  · intro r hr
    have hp : Real.exp (-b * r) / b < m := he ▸ hdec hr
    obtain ⟨p, hrp, hpm⟩ := exists_between hp
    have hr' := (tendsto_order.mp (upperGaussianTail_threshold_limit hσ r)).2 p hrp
    have hm' := (tendsto_order.mp hprob).1 p hpm
    filter_upwards [eventually_gt_atTop (0 : ℝ), hr', hm'] with R hR h₁ h₂
    exact lt_of_not_ge fun hs => (not_lt_of_ge (mono R hR hs)) (h₁.trans h₂)

end Journal.Gaussian.Threshold
