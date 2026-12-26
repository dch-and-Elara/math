import ClassicalAchieve.Witness
import Achieve.ScalarPenalty

namespace Journal.ClassicalAchieve

open Gaussian Gaussian.Threshold Gaussian.Achieve Journal.Receiver Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal

set_option maxRecDepth 4096
set_option maxHeartbeats 900000

noncomputable section

variable {d : ℕ} {ι : Type} [Fintype ι] [LinearOrder ι]

theorem backing_eq_dilated (σ t : ℝ) (x : Signal d) :
    backing σ t x = dilatedNoise (outputScale σ t) x := by
  let v := 1 + extraVariance σ t
  have hv : 0 < v := add_pos_of_pos_of_nonneg zero_lt_one (extraVariance_nonneg σ t)
  have hvar : Posterior.variance (affineSlope σ t * σ) = v := by
    rw [Posterior.variance, mul_pow]
    rfl
  unfold backing Posterior.observationPDF
  rw [hvar]
  change Real.exp (-‖x‖ ^ 2 / (2*v)) / (Real.sqrt (2*Real.pi*v)) ^ d =
    (Real.sqrt v ^ d)⁻¹ * (noiseLikelihood ((Real.sqrt v)⁻¹ • x)).toReal
  rw [noiseLikelihood, ENNReal.toReal_ofReal (by positivity), norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr hv)), mul_pow, inv_pow, Real.sq_sqrt hv.le,
    Real.sqrt_mul (by positivity : 0 ≤ 2*Real.pi) v, mul_pow]
  rw [show -(v⁻¹ * ‖x‖ ^ 2) / 2 = -‖x‖ ^ 2 / (2 * v) by field_simp]
  simp only [div_eq_mul_inv,mul_inv]
  ring

omit [Fintype ι] in
theorem offer_width_bound (e : ι → Signal d) (he : ∀ i, ‖e i‖ = 1)
    (σ z r t : ℝ) (i : ι) {y : Signal d} (hy : y ∈ offers e σ z r t i) :
    ‖centres e σ z (observationScale t) i - baseAction σ t y‖ ^ 2 ≤
      offeredWidth σ z r t ^ 2 := by
  let R := observationScale t
  let c := centres e σ z R i
  have hc : ‖c‖ = |height σ R z| := centre_norm e he _ _ _ _
  have hdist : dist y c < r * R := offered_inside (c := centres e σ z R) (i := i) hy
  have hn : ‖y‖ ≤ |height σ R z| + r * R := by
    rw [dist_eq_norm] at hdist
    linarith [norm_le_norm_sub_add y c]
  apply pow_le_pow_left₀ (norm_nonneg _)
  refine (norm_sub_le _ _).trans ?_
  change ‖c‖ + ‖betaSlope σ t • y‖ ≤ _
  rw [hc, norm_smul, Real.norm_eq_abs, abs_of_nonneg (betaSlope_nonneg _ _)]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hn (betaSlope_nonneg _ _))

def scalarOverlap (e : ι → Signal d) (σ m z t : ℝ) (i : ι) (v : ℝ) := overlapFactor
  (scalarDensity (outputScale σ t) v)
  (mass e σ m t i * phi (v - height σ (observationScale t) z))

def singlePenalty (e : ι → Signal d) (σ m z r t : ℝ) (i : ι) :=
  offeredWidth σ z r t ^ 2 * ∫ v, scalarOverlap e σ m z t i v

theorem scalarOverlap_nonneg (e : ι → Signal d) (σ m z t : ℝ) (i : ι) (v : ℝ) :
    0 ≤ scalarOverlap e σ m z t i v := by
  have ha := scalarDensity_pos (outputScale_pos σ t) v
  have hb := mul_nonneg (show 0 ≤ mass e σ m t i from measureReal_nonneg) (phi_pos (v - height σ (observationScale t) z)).le
  exact div_nonneg (mul_nonneg ha.le hb) (add_nonneg ha.le hb)

theorem scalarOverlap_integrable (e : ι → Signal d) (σ m z t : ℝ) (i : ι) :
    Integrable (scalarOverlap e σ m z t i) := by
  let H := height σ (observationScale t) z
  let w := mass e σ m t i
  have hw : 0 ≤ w := measureReal_nonneg
  have ha : Measurable (scalarDensity (outputScale σ t)) :=
    measurable_const.mul ((measurable_gaussianPDFReal 0 1).comp (measurable_id.div measurable_const))
  have hb : Measurable (fun v => w * phi (v-H)) :=
    measurable_const.mul ((measurable_gaussianPDFReal 0 1).comp (measurable_id.sub measurable_const))
  have h1 : Measurable (scalarOverlap e σ m z t i) := (ha.mul hb).div (ha.add hb)
  apply ((integrable_gaussianPDFReal H 1).const_mul w).mono' h1.aestronglyMeasurable
  filter_upwards with v
  rw [Real.norm_eq_abs, abs_of_nonneg (scalarOverlap_nonneg e σ m z t i v)]
  have ha := scalarDensity_pos (outputScale_pos σ t) v
  have hB : w * phi (v - H) = w * gaussianPDFReal H 1 v := by rw [phi,gaussianPDFReal_sub,zero_add]
  refine le_trans ?_ hB.le
  exact (overlap_variational ha (mul_nonneg hw (phi_pos _).le) 0).trans
    (by rw [zero_pow (by decide : 2 ≠ 0),mul_zero,zero_add,sub_zero,one_pow,mul_one])

theorem singlePenalty_nonneg (e : ι → Signal d) (σ m z r t : ℝ) (i : ι) :
    0 ≤ singlePenalty e σ m z r t i :=
  mul_nonneg (sq_nonneg _) (integral_nonneg (scalarOverlap_nonneg e σ m z t i))

def offeredLoss (e : ι → Signal d) (σ m z r t : ℝ) (i : ι) : ℝ≥0∞ :=
  ∫⁻ y in offers e σ z r t i, ENNReal.ofReal
    (overlapFactor (backing σ t y) (active e σ m z t i y) *
      ‖centres e σ z (observationScale t) i - baseAction σ t y‖ ^ 2)

theorem offeredLoss_le (e : ι → Signal d) (he : ∀ i, ‖e i‖ = 1) (σ m z r t : ℝ) (i : ι) :
    offeredLoss e σ m z r t i ≤ ENNReal.ofReal (singlePenalty e σ m z r t i) := by
  let K := fun y : Signal d => overlapFactor (backing σ t y) (active e σ m z t i y)
  let L := offeredWidth σ z r t ^ 2
  have hl : 0 ≤ L := sq_nonneg _
  have hk (y : Signal d) : 0 ≤ K y :=
    div_nonneg (mul_nonneg (backing_pos _ _ _).le (active_nonneg e σ m z t i y))
      (add_nonneg (backing_pos _ _ _).le (active_nonneg e σ m z t i y))
  have hh : (∫⁻ y, ENNReal.ofReal (K y)) ≤ ∫⁻ v, ENNReal.ofReal (scalarOverlap e σ m z t i v) := by
    simp only [K, backing_eq_dilated]
    simpa only [one_mul, active, centres, scalarOverlap, phi] using overlap_projection_bound (outputScale_pos σ t)
      (β := 1) zero_lt_one (show 0 ≤ mass e σ m t i from measureReal_nonneg)
      (height σ (observationScale t) z) (he i)
  calc
    _ ≤ ∫⁻ y in offers e σ z r t i, ENNReal.ofReal L * ENNReal.ofReal (K y) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (offered_measurable (centres e σ z (observationScale t))
        (r * observationScale t) i)] with y hy
      rw [← ENNReal.ofReal_mul hl, mul_comm L]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (offer_width_bound e he _ _ _ _ i hy) (hk y))
    _ ≤ ∫⁻ y, ENNReal.ofReal L * ENNReal.ofReal (K y) := setLIntegral_le_lintegral _ _
    _ ≤ _ := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,singlePenalty,
        ENNReal.ofReal_mul (sq_nonneg _),
        ofReal_integral_eq_lintegral_ofReal (scalarOverlap_integrable e σ m z t i)
          (ae_of_all _ (scalarOverlap_nonneg e σ m z t i))]
      exact mul_le_mul_of_nonneg_left hh (by positivity)

def penaltyLimit (σ m z : ℝ) : ℝ :=
  crossoverConstant σ * m ^ crossoverPower σ * Real.exp (-crossoverPower σ * z)

theorem singlePenalty_limit (e : ι → Signal d) (he : ∀ i, ‖e i‖ = 1)
    (hi : Function.Injective e) {σ m : ℝ} (hs : 1/2 < σ) (hm : 0 < m) (z r : ℝ) (i : ι) :
    Tendsto (fun t => singlePenalty e σ m z r t i / (t * rareMassScale σ t)) cheapLimit
      (𝓝 (penaltyLimit σ m z)) := by
  let : cheapLimit.IsCountablyGenerated := by unfold cheapLimit; infer_instance
  have h := normalizedOverlapPenalty_tendsto_of_scale hs (β := 1) (w := 1) zero_lt_one
    zero_lt_one hm observationScale_tendsto (mass_limit e hs hm he hi i) (extraVariance_vanishes σ) z
  have h1 := (offeredWidth_ratio hs z r).mul h
  simp only [one_mul, mul_one, Real.one_rpow] at h1
  change Tendsto _ _ (𝓝 (penaltyLimit σ m z)) at h1
  apply h1.congr'
  have ha : 0 < signalRadius σ := lt_trans (by norm_num) (signalRadius_gt_two hs)
  have hh := (plateau_height_limit σ z).comp observationScale_tendsto
  have hh' : ∀ᶠ t in cheapLimit, 0 < t ∧ t < 1 :=
    eventually_cheapLimit_iff.mpr ⟨1,zero_lt_one,fun _ hp hl => ⟨hp,hl⟩⟩
  filter_upwards [hh', observationScale_tendsto.eventually (eventually_gt_atTop (0:ℝ)),
    hh.eventually (Ioi_mem_nhds ha)] with t ht hR hH
  have hheight : 0 < height σ (observationScale t) z := (div_pos_iff_of_pos_right hR).mp hH
  have hP : 0 < rareMassScale σ t := sourceMass_pos σ hR
  have hfun (x : ℝ) : overlapFactor (referenceLaw 1 (extraVariance σ t) x)
      (activeLaw σ (observationScale t) 1 (mass e σ m t i / rareMassScale σ t) z x) =
      scalarOverlap e σ m z t i x := by
    unfold scalarOverlap activeLaw referenceLaw scalarDensity outputScale
    rw [one_mul, one_mul, sourceMass_eq, div_mul_cancel₀ _ hP.ne']
  simp only [normalizedOverlapPenalty,hfun,tariff_observationScale ht.1 ht.2.le,
    sourceMass_eq,singlePenalty]
  have htpos := ht.1
  field_simp

def missPenalty (e : ι → Signal d) (σ m z r t : ℝ) (i : ι) : ℝ :=
  mass e σ m t i * ∫ n in miss e σ z r (observationScale t) i,
    missBound (height σ (observationScale t) z) n ∂sourceLaw d 1

theorem missPenalty_nonneg (e : ι → Signal d) (σ m z r t : ℝ) (i : ι) :
    0 ≤ missPenalty e σ m z r t i :=
  mul_nonneg measureReal_nonneg (integral_nonneg fun _ => by unfold missBound; positivity)

theorem missPenalty_limit (e : ι → Signal d) (he : ∀ i, ‖e i‖ = 1)
    (hi : Function.Injective e) {σ m r : ℝ} (hs : 1/2 < σ) (hm : 0 < m) (hr : 1 < r)
    (hd : Pairwise fun i j => 2 ≤ dist (signalRadius σ • e i) (signalRadius σ • e j))
    (z : ℝ) (i : ι) :
    Tendsto (fun t => missPenalty e σ m z r t i / (t * rareMassScale σ t)) cheapLimit (𝓝 0) := by
  have h1 := mass_limit e hs hm he hi i
  have h2 := (miss_integral_limit e hs hr hd z i).comp observationScale_tendsto
  have h := h1.mul h2
  rw [mul_zero] at h
  apply h.congr'
  apply eventually_cheapLimit_iff.mpr
  refine ⟨1, zero_lt_one, fun t ht ht1 => ?_⟩
  simp only [Function.comp_def, missPenalty, tariff_observationScale ht ht1.le, div_eq_mul_inv, mul_inv]
  ring

end

end Journal.ClassicalAchieve
