import Gaussian.OverlapProjection
import Readout.Active

namespace Journal.Receiver
open Journal.Gaussian Gaussian.Threshold Filter MeasureTheory Journal.Readout
open scoped Topology ENNReal

set_option maxRecDepth 4096

noncomputable def extraVariance (σ t : ℝ) := affineSlope σ t ^ 2 * σ ^ 2

noncomputable def outputScale (σ t : ℝ) := Real.sqrt (1 + extraVariance σ t)

theorem extraVariance_nonneg (σ t : ℝ) : 0 ≤ extraVariance σ t := by
  unfold extraVariance
  positivity

theorem outputScale_pos (σ t : ℝ) : 0 < outputScale σ t :=
  Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg zero_lt_one (extraVariance_nonneg σ t))

theorem outputDensity_eq_dilated (σ t : ℝ) (x : Signal 4) :
    outputDensity σ t x = dilatedNoise (outputScale σ t) x := by
  let v := 1 + extraVariance σ t
  have hv : 0 < v := add_pos_of_pos_of_nonneg zero_lt_one (extraVariance_nonneg σ t)
  change Real.exp (-‖x‖ ^ 2 / (2*v)) / (Real.sqrt (2*Real.pi*v)) ^ 4 =
    (Real.sqrt v ^ 4)⁻¹ * (noiseLikelihood ((Real.sqrt v)⁻¹ • x)).toReal
  rw [noiseLikelihood, ENNReal.toReal_ofReal (by positivity), norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr hv)), mul_pow, inv_pow, Real.sq_sqrt hv.le,
    Real.sqrt_mul (by positivity : 0 ≤ 2*Real.pi) v, mul_pow]
  rw [show -(v⁻¹ * ‖x‖ ^ 2) / 2 = -‖x‖ ^ 2 / (2 * v) by field_simp]
  simp only [div_eq_mul_inv,mul_inv]
  ring

theorem extraVariance_vanishes (σ : ℝ) :
    Tendsto (fun t => observationScale t ^ 2 * extraVariance σ t) cheapLimit (𝓝 0) := by
  have ht : Tendsto (fun t : ℝ => t) cheapLimit (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hz := (sq_exp_zero (by norm_num : (0 : ℝ) < 1/2)).comp observationScale_tendsto
  have h := ((hz.mul ht).mul ((affineSlope_limit σ).pow 2)).mul_const (σ^2)
  simp only [mul_zero,zero_mul] at h
  apply h.congr'
  apply eventually_cheapLimit_iff.mpr
  refine ⟨1,zero_lt_one,fun t hp hl => ?_⟩
  simp only [Function.comp_def,extraVariance,
    show -(1/2 : ℝ) * observationScale t ^ 2 = -(observationScale t)^2 / 2 by ring]
  rw [← tariff,tariff_observationScale hp hl.le]
  field_simp

theorem betaSlope_nonneg (σ t : ℝ) : 0 ≤ betaSlope σ t := by
  unfold betaSlope
  positivity

theorem betaSlope_zero (σ : ℝ) : Tendsto (betaSlope σ) cheapLimit (𝓝 0) := by
  have ht : Tendsto (fun t : ℝ => t) cheapLimit (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have ha : Tendsto (affineSlope σ) cheapLimit (𝓝 0) := by
    have h := (affineSlope_limit σ).mul ht
    rw [mul_zero] at h
    apply h.congr'
    exact eventually_cheapLimit_iff.mpr ⟨1,zero_lt_one,fun _ hp _ => div_mul_cancel₀ _ hp.ne'⟩
  have hv : Tendsto (extraVariance σ) cheapLimit (𝓝 0) := by
    unfold extraVariance
    simpa using (ha.pow 2).mul_const (σ^2)
  have h := hv.div (hv.const_add 1) (by norm_num : (1:ℝ) + 0 ≠ 0)
  simp only [add_zero,zero_div] at h
  exact h

noncomputable def offeredWidth (σ z r t : ℝ) :=
  let H := height σ (observationScale t) z
  |H| + betaSlope σ t * (|H| + r * observationScale t)

theorem offer_error_bound (σ z r t : ℝ) (i : Label) {y : Signal 4}
    (hy : y ∈ offerSet σ z r t i) :
    ‖plateauCenters σ z (observationScale t) i - betaSlope σ t • y‖ ^ 2 ≤
      offeredWidth σ z r t ^ 2 := by
  let R := observationScale t
  let c := plateauCenters σ z R i
  have hc : ‖c‖ = |height σ R z| := by
    unfold c plateauCenters
    rw [norm_smul,Real.norm_eq_abs,signalDirection_unit,mul_one]
  have hdist : dist y c < r * R := nearestOffers_inside (plateauCenters σ z R) (r*R) hy
  have hn : ‖y‖ ≤ |height σ R z| + r * R := by
    rw [dist_eq_norm] at hdist
    linarith [norm_le_norm_sub_add y c]
  apply pow_le_pow_left₀ (norm_nonneg _)
  refine (norm_sub_le _ _).trans ?_
  change ‖c‖ + _ ≤ |height σ R z| + betaSlope σ t * (|height σ R z| + r * R)
  rw [hc,norm_smul,Real.norm_eq_abs,abs_of_nonneg (betaSlope_nonneg _ _)]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hn (betaSlope_nonneg _ _))

theorem offeredWidth_ratio {σ : ℝ} (hs : 1/2 < σ) (z r : ℝ) :
    Tendsto (fun t => (offeredWidth σ z r t / height σ (observationScale t) z)^2)
      cheapLimit (𝓝 1) := by
  have hh := (plateau_height_limit σ z).comp observationScale_tendsto
  have ha : 0 < signalRadius σ := lt_trans (by norm_num) (signalRadius_gt_two hs)
  have h := ((hh.add ((betaSlope_zero σ).mul (hh.add_const r))).div hh ha.ne').pow 2
  simp only [zero_mul,add_zero,div_self ha.ne',one_pow] at h
  apply h.congr'
  filter_upwards [hh.eventually (Ioi_mem_nhds ha),observationScale_tendsto.eventually
    (eventually_gt_atTop (0:ℝ))] with t h1 h2
  have hp : 0 < height σ (observationScale t) z := (div_pos_iff_of_pos_right h2).mp h1
  simp only [Function.comp_def,Pi.div_apply,offeredWidth,abs_of_pos hp]
  field_simp <;> ring

#print axioms offeredWidth_ratio
end Journal.Receiver

