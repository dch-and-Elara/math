import Localization.Bounds
import Gaussian.RareParameters
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

namespace Journal.Localization

open Journal.Gaussian Journal.Comparison MeasureTheory Filter Set
open scoped ENNReal Topology

variable {d : ℕ}

theorem observationScale_parameters {t : ℝ} (ht : 0 < t) (ht1 : t < 1) :
    0 < observationScale t ∧ observationScale t ^ 2 = -2 * Real.log t := by
  have hlog : 0 < Real.log (1 / t) := Real.log_pos ((lt_div_iff₀ ht).mpr (by simpa using ht1))
  have hrad : 0 < 2 * Real.log (1 / t) := mul_pos (by norm_num) hlog
  refine ⟨Real.sqrt_pos.mpr hrad, ?_⟩
  rw [observationScale, Real.sq_sqrt hrad.le, one_div, Real.log_inv]
  ring

theorem observationScale_tendsto_atTop : Tendsto observationScale cheapLimit atTop := by
  unfold cheapLimit
  have ht := Real.tendsto_log_nhdsGT_zero.atBot_mul_const_of_neg (show (-2 : ℝ) < 0 by norm_num)
  convert Real.tendsto_sqrt_atTop.comp ht using 1
  funext t
  simp only [observationScale, Function.comp_apply, one_div, Real.log_inv]
  congr 1
  ring

/-- Standard Gaussian reference on the scaled observation, expressed in physical coordinates. -/
noncomputable def referenceDensity (d : ℕ) (R : ℝ) (y : Signal d) : ℝ≥0∞ :=
  ENNReal.ofReal ((R ^ d)⁻¹) * noiseLikelihood (R⁻¹ • y)

theorem measurable_referenceDensity (d : ℕ) (R : ℝ) : Measurable (referenceDensity d R) :=
  measurable_const.mul ((noiseLikelihood_measurable d).comp (by fun_prop))

theorem sourceLaw_eq_referenceDensity (d : ℕ) {R : ℝ} (hR : 0 < R) :
    sourceLaw d R = (volume : Measure (Signal d)).withDensity (referenceDensity d R) := by
  let f : Signal d → Signal d := fun x => R • x
  have hf : Measurable f := by unfold f; fun_prop
  have hsource : sourceLaw d R = (sourceLaw d 1).map f := by
    simp [sourceLaw, f, Measure.map_id']
  have hvol : (volume : Measure (Signal d)).map f =
      ENNReal.ofReal ((R ^ d)⁻¹) • (volume : Measure (Signal d)) := by
    simpa only [f, finrank_euclideanSpace_fin, abs_of_pos (inv_pos.mpr (pow_pos hR d))] using
      (Measure.map_addHaar_smul (volume : Measure (Signal d)) hR.ne')
  apply Measure.ext_of_lintegral
  intro g hg
  have hgF : Measurable (fun x => g (f x)) := hg.comp hf
  rw [hsource, lintegral_map hg hf, physical_noise_test hgF,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_referenceDensity d R) hg]
  let G (y : Signal d) := noiseLikelihood (R⁻¹ • y) * g y
  have hG : Measurable G := ((noiseLikelihood_measurable d).comp (by fun_prop)).mul hg
  calc
    _ = ∫⁻ y, G y ∂(volume : Measure (Signal d)).map f := by
      rw [lintegral_map hG hf]
      simp only [G, f, smul_smul, inv_mul_cancel₀ hR.ne', one_smul]
    _ = ENNReal.ofReal ((R ^ d)⁻¹) * ∫⁻ y, G y := by
      rw [hvol, lintegral_smul_measure, smul_eq_mul]
    _ = ∫⁻ y, referenceDensity d R y * g y := by
      rw [← lintegral_const_mul _ hG]
      simp only [referenceDensity, G, mul_assoc]

theorem observationMass_reference (hR : 0 < R) {W : Set (Signal d)} (hW : MeasurableSet W) :
    observationMass W (referenceDensity d R) = sourceLaw d R W := by
  rw [sourceLaw_eq_referenceDensity d hR, withDensity_apply _ hW]
  rfl

theorem receiverMass_le_observationMass (p : NonSignalingPolicy d) (W B : Set (Signal d))
    (ρ : Signal d → ℝ≥0∞) : receiverMass p W B ρ ≤ observationMass W ρ := by
  unfold receiverMass observationMass
  exact lintegral_mono fun y => mul_le_of_le_one_right' prob_le_one

theorem observationMass_rescaled (hR : 0 < R) {W : Set (Signal d)} (hW : MeasurableSet W) :
    observationMass ((fun y : Signal d => R⁻¹ • y) ⁻¹' W) (referenceDensity d R) = sourceLaw d 1 W := by
  have hinv : Measurable (fun y : Signal d => R⁻¹ • y) := by fun_prop
  rw [observationMass_reference hR (hW.preimage hinv), ← Measure.map_apply hinv hW,
    sourceLaw, Measure.map_map hinv (by fun_prop)]
  simp only [Function.comp_def, smul_smul, inv_mul_cancel₀ hR.ne', one_smul]
  simp [sourceLaw, Measure.map_id']

theorem observationMass_rescaled_pos (hR : 0 < R) {W : Set (Signal d)} (hW : IsOpen W) (hne : W.Nonempty) :
    0 < observationMass ((fun y : Signal d => R⁻¹ • y) ⁻¹' W) (referenceDensity d R) := by
  rw [observationMass_rescaled hR hW.measurableSet, physical_noiseLaw,
    withDensity_apply _ hW.measurableSet, setLIntegral_pos_iff (noiseLikelihood_measurable d)]
  have hs : Function.support (noiseLikelihood (d := d)) = univ := by
    ext x
    have hp : 0 < noiseLikelihood x := by unfold noiseLikelihood; positivity
    exact iff_true_intro hp.ne'
  rw [hs, univ_inter]
  exact hW.measure_pos volume hne

theorem rescaled_open_box_not_tendsto_zero {ι : Type*} {l : Filter ι} [l.NeBot] {R : ι → ℝ}
    (hR : ∀ᶠ n in l, 0 < R n) {W : Set (Signal d)} (hW : IsOpen W) (hne : W.Nonempty) :
    ¬ Tendsto (fun n => (sourceLaw d (R n)).real ((fun y : Signal d => (R n)⁻¹ • y) ⁻¹' W)) l (𝓝 0) := by
  intro hzero
  have heq : ∀ᶠ n in l, (sourceLaw d (R n)).real ((fun y : Signal d => (R n)⁻¹ • y) ⁻¹' W) =
      (sourceLaw d 1).real W := by
    filter_upwards [hR] with n hn
    change (sourceLaw d (R n) _).toReal = (sourceLaw d 1 W).toReal
    rw [← observationMass_reference hn (hW.measurableSet.preimage (by fun_prop)),
      observationMass_rescaled hn hW.measurableSet]
  have hp : 0 < sourceLaw d 1 W := by
    rw [← observationMass_rescaled zero_lt_one hW.measurableSet]
    exact observationMass_rescaled_pos zero_lt_one hW hne
  have hp' : 0 < (sourceLaw d 1).real W := ENNReal.toReal_pos hp.ne' (measure_ne_top _ _)
  exact hp'.ne' (tendsto_nhds_unique (hzero.congr' heq) tendsto_const_nhds).symm

theorem referenceDensity_le (d : ℕ) (R : ℝ) (y : Signal d) :
    referenceDensity d R y ≤ ENNReal.ofReal ((R ^ d)⁻¹) * gaussianFloor d 0 := by
  apply mul_le_mul_right
  unfold noiseLikelihood gaussianFloor
  apply ENNReal.ofReal_le_ofReal
  exact div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg ‖R⁻¹ • y‖])) (by positivity)

private theorem gaussianFloor_scale {R t : ℝ} (ht : 0 < t) (hR : R ^ 2 = -2 * Real.log t) (r : ℝ) :
    gaussianFloor d (r * R) = ENNReal.ofReal (t ^ (r ^ 2) / Real.sqrt (2 * Real.pi) ^ d) := by
  have he : -( (r * R) ^ 2) / 2 = Real.log t * r ^ 2 := by rw [mul_pow, hR]; ring
  rw [gaussianFloor, he, Real.rpow_def_of_pos ht]

/-- A Gaussian bound on the source factor of `@drop`. Increasing `S` makes the
    exponent approach `r^2 / σ^2` from below. -/
theorem source_box_mass_le (σ S r R t : ℝ) (hσ : 0 < σ) (hσS : σ ≤ S)
    (hr : 0 ≤ r) (hR : 0 < R) (ht : 0 < t) (hscale : R ^ 2 = -2 * Real.log t)
    {I : Set (Signal d)} (hI : MeasurableSet I) (houter : ∀ x ∈ I, r * R ≤ ‖x‖) :
    sourceLaw d σ I ≤ ENNReal.ofReal ((S / σ) ^ d * t ^ (r ^ 2 * ((σ⁻¹) ^ 2 - (S⁻¹) ^ 2))) := by
  have hS := hσ.trans_le hσS
  let c := (σ⁻¹) ^ 2 - (S⁻¹) ^ 2
  let K := ENNReal.ofReal ((S / σ) ^ d * t ^ (r ^ 2 * c))
  have hc : 0 ≤ c := sub_nonneg.mpr (pow_le_pow_left₀ (inv_nonneg.mpr hS.le) (inv_anti₀ hσ hσS) 2)
  have hφ (s : ℝ) (hs : 0 < s) (x : Signal d) : referenceDensity d s x =
      ENNReal.ofReal ((s ^ d)⁻¹ * (Real.exp (-((s⁻¹ * ‖x‖) ^ 2) / 2) / Real.sqrt (2 * Real.pi) ^ d)) := by
    unfold referenceDensity noiseLikelihood
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs), ← ENNReal.ofReal_mul (by positivity)]
  have hpoint (x : Signal d) (hx : x ∈ I) : referenceDensity d σ x ≤ K * referenceDensity d S x := by
    rw [hφ σ hσ x, hφ S hS x]
    unfold K
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hnorm := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg hr hR.le) (houter x hx) 2) hc
    have hscale' : Real.log t * (r ^ 2 * c) = -((r * R) ^ 2) * c / 2 := by
      rw [mul_pow, hscale]
      ring
    have hexp : -((σ⁻¹ * ‖x‖) ^ 2) / 2 ≤ Real.log t * (r ^ 2 * c) + -((S⁻¹ * ‖x‖) ^ 2) / 2 := by
      rw [hscale']
      dsimp only [c] at hnorm ⊢
      nlinarith only [hnorm]
    have hcoef : (σ ^ d)⁻¹ = (S / σ) ^ d * (S ^ d)⁻¹ := by
      rw [div_pow]
      field_simp [pow_ne_zero d hσ.ne', pow_ne_zero d hS.ne']
    rw [hcoef, Real.rpow_def_of_pos ht]
    calc
      _ ≤ ((S / σ) ^ d * (S ^ d)⁻¹) *
          (Real.exp (Real.log t * (r ^ 2 * c) + -((S⁻¹ * ‖x‖) ^ 2) / 2) / Real.sqrt (2 * Real.pi) ^ d) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (Real.exp_le_exp.mpr hexp) (by positivity)) (by positivity)
      _ = _ := by rw [Real.exp_add]; ring
  change sourceLaw d σ I ≤ K
  rw [← mul_one K]
  calc
    _ = ∫⁻ x in I, referenceDensity d σ x := by rw [sourceLaw_eq_referenceDensity d hσ, withDensity_apply _ hI]
    _ ≤ ∫⁻ x in I, K * referenceDensity d S x :=
      setLIntegral_mono (measurable_const.mul (measurable_referenceDensity d S)) hpoint
    _ ≤ K * 1 := by
      rw [lintegral_const_mul _ (measurable_referenceDensity d S), ← observationMass, observationMass_reference hS hI]
      exact mul_le_mul_right prob_le_one K

/-- As the affine slope becomes small, the source exception in `@local` can be
    bounded with any fixed outer source radius `r` for which `|a| * r ≤ z`. -/
theorem sourceTail_at_scale_le (σ S a z r R t : ℝ) (hσ : 0 < σ) (hσS : σ ≤ S)
    (hr : 0 ≤ r) (hR : 0 < R) (ht : 0 < t) (hscale : R ^ 2 = -2 * Real.log t) (ha : |a| * r ≤ z) :
    sourceTail d σ a (z * R) ≤ ENNReal.ofReal ((S / σ) ^ d * t ^ (r ^ 2 * ((σ⁻¹) ^ 2 - (S⁻¹) ^ 2))) := by
  unfold sourceTail
  refine source_box_mass_le σ S r R t hσ hσS hr hR ht hscale (measurableSet_lt measurable_const (by fun_prop)) ?_
  intro x hx
  change z * R < ‖a • x‖ at hx
  rw [norm_smul, Real.norm_eq_abs] at hx
  by_contra! h
  exact (not_lt_of_ge ((mul_le_mul_of_nonneg_left h.le (abs_nonneg a)).trans
    (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right ha hR.le))) hx

private theorem scale_ratio {R t z : ℝ} (hR : 0 < R) (ht : 0 < t) (hz : 0 < z)
    (hs : R ^ 2 = -2 * Real.log t) (r : ℝ) (x : ℝ) :
    (ENNReal.ofReal ((R ^ d)⁻¹) * gaussianFloor d 0).toReal *
      (x * t * R ^ 2 / ((gaussianFloor d (r * R)).toReal * (z * R) ^ 2)) =
      x / z ^ 2 * (t ^ (1 - r ^ 2) / R ^ d) := by
  have hnorm : 0 < Real.sqrt (2 * Real.pi) ^ d := by positivity
  have hrpow : 0 < t ^ (r ^ 2) := Real.rpow_pos_of_pos ht _
  have hzero : (gaussianFloor d 0).toReal = 1 / Real.sqrt (2 * Real.pi) ^ d := by
    unfold gaussianFloor
    rw [ENNReal.toReal_ofReal (by positivity)]
    norm_num
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), hzero,
    gaussianFloor_scale ht hs, ENNReal.toReal_ofReal (div_nonneg hrpow.le hnorm.le),
    Real.rpow_sub ht, Real.rpow_one]
  field_simp [hR.ne', hz.ne', hrpow.ne', hnorm.ne']

/-- The `@local` power bound using the finite retained costs from `@coarse`.
    The source exception is kept as its actual Gaussian probability. -/
theorem local_at_scale (σ a b κ z r R t K₁ K₂ : ℝ) (p : NonSignalingPolicy d)
    (ht : 0 < t) (hR : 0 < R) (hscale : R ^ 2 = -2 * Real.log t) (hz : 0 < z)
    (hb : 0 ≤ b) (hb' : b ≤ 1) (hbz : b * r ≤ z)
    {W : Set (Signal d)} (hW : MeasurableSet W) (hWball : ∀ y ∈ W, ‖y‖ ≤ r * R)
    (hDs : senderEnergy σ a (κ * R) p ≠ ⊤) (hTr : retainedTracking σ a b (κ * R) p ≠ ⊤)
    (heffort : (senderEnergy σ a (κ * R) p).toReal ≤ K₁ * (senderLaw σ p).real (discarded a (κ * R)) * R ^ 2)
    (htrack : (retainedTracking σ a b (κ * R) p).toReal ≤ K₂ * (senderLaw σ p).real (discarded a (κ * R)) * t * R ^ 2) :
    (receiverMass p W (receiverTail (3 * (z * R))) (referenceDensity d R)).toReal ≤
      (1 + K₁ / z ^ 2) * (senderLaw σ p).real (discarded a (κ * R)) + (sourceTail d σ a (z * R)).toReal +
      K₂ / z ^ 2 * (senderLaw σ p).real (discarded a (κ * R)) * (t ^ (1 - (r + 2 * z) ^ 2) / R ^ d) := by
  let C := ENNReal.ofReal ((R ^ d)⁻¹) * gaussianFloor d 0
  let q := senderLaw σ p (discarded a (κ * R))
  let Q := receiverMass p W (receiverTail (3 * (z * R))) (referenceDensity d R)
  let E := senderEnergy σ a (κ * R) p / ENNReal.ofReal ((z * R) ^ 2)
  let S := sourceTail d σ a (z * R)
  let L := gaussianFloor d ((r + 2 * z) * R) * ENNReal.ofReal ((z * R) ^ 2)
  let T := C * (retainedTracking σ a b (κ * R) p / L)
  have hzR := mul_pos hz hR
  have hG := local_bound σ a b (κ * R) (z * R) (r * R) p hzR hb hb'
    (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hbz hR.le) hW hWball
    (measurable_referenceDensity d R) (fun y _ => referenceDensity_le d R y)
  rw [show r * R + 2 * (z * R) = (r + 2 * z) * R by ring] at hG
  have hobs : observationMass W (referenceDensity d R) ≤ 1 := by
    rw [observationMass_reference hR hW]
    exact prob_le_one
  have hQ : Q ≤ q + E + S + T := hG.trans (add_le_add (mul_le_of_le_one_right' hobs) le_rfl)
  have hZ : ENNReal.ofReal ((z * R) ^ 2) ≠ 0 := (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hzR)).ne'
  have hE := ENNReal.div_ne_top hDs hZ
  have hS : S ≠ ⊤ := measure_ne_top _ _
  have hq : q ≠ ⊤ := measure_ne_top _ _
  have hL : L ≠ 0 := mul_ne_zero (gaussianFloor_ne_zero d _) hZ
  have hT : T ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
    (ENNReal.div_ne_top hTr hL)
  have hQ' := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr
    ⟨ENNReal.add_ne_top.mpr ⟨hq, hE⟩, hS⟩, hT⟩) hQ
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨hq, hE⟩, hS⟩) hT,
    ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hq, hE⟩) hS, ENNReal.toReal_add hq hE] at hQ'
  change Q.toReal ≤ q.toReal + E.toReal + S.toReal + T.toReal at hQ'
  have hE' : E.toReal ≤ K₁ * q.toReal / z ^ 2 := by
    unfold E
    rw [ENNReal.toReal_div, ENNReal.toReal_ofReal (sq_nonneg _)]
    calc
      _ ≤ (K₁ * q.toReal * R ^ 2) / (z * R) ^ 2 := div_le_div_of_nonneg_right heffort (sq_nonneg _)
      _ = _ := by field_simp [hz.ne', hR.ne']
  have hT' : T.toReal ≤ K₂ / z ^ 2 * q.toReal * (t ^ (1 - (r + 2 * z) ^ 2) / R ^ d) := by
    simp only [T, L, ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_ofReal (sq_nonneg _)]
    calc
      _ ≤ C.toReal * (K₂ * q.toReal * t * R ^ 2 / ((gaussianFloor d ((r + 2 * z) * R)).toReal * (z * R) ^ 2)) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right htrack (by positivity)) ENNReal.toReal_nonneg
      _ = _ := by
        change (ENNReal.ofReal ((R ^ d)⁻¹) * gaussianFloor d 0).toReal * _ = _
        rw [scale_ratio hR ht hz hscale]
        ring
  change Q.toReal ≤ (1 + K₁ / z ^ 2) * q.toReal + S.toReal +
    K₂ / z ^ 2 * q.toReal * (t ^ (1 - (r + 2 * z) ^ 2) / R ^ d)
  exact (hQ'.trans (add_le_add (add_le_add (add_le_add le_rfl hE') le_rfl) hT')).trans_eq (by ring)

/-- Rare-box form of `@drop`. The geometric bounds are the receiver gap and
    the maximum distance from a sender action in the box to an observation in `W`. -/
theorem drop_tracking_at_scale (σ a κ v g τ R t K : ℝ) (p : NonSignalingPolicy d)
    (ht : 0 < t) (hR : 0 < R) (hscale : R ^ 2 = -2 * Real.log t) (hg : 0 < g)
    {A : Set (SenderMark d)} {I W : Set (Signal d)}
    (hA : MeasurableSet A) (hI : MeasurableSet I) (hW : MeasurableSet W)
    (hAI : A ⊆ Prod.fst ⁻¹' I) (hD : A ⊆ discarded a (κ * R))
    (hgap : ∀ m ∈ A, (v + g) * R ≤ ‖m.2‖) (hdist : ∀ m ∈ A, ∀ y ∈ W, ‖y - m.2‖ ≤ τ * R)
    (hT : discardedTracking σ a (κ * R) p ≠ ⊤)
    (htrack : (discardedTracking σ a (κ * R) p).toReal ≤
      K * (senderLaw σ p).real (discarded a (κ * R)) * t * R ^ 2) :
    (senderLaw σ p).real A * (sourceLaw d R).real W ≤
      (sourceLaw d σ).real I * (receiverMass p W (receiverTail (v * R)) (referenceDensity d R)).toReal +
        K / g ^ 2 * (senderLaw σ p).real (discarded a (κ * R)) * (t ^ (1 - τ ^ 2) / R ^ d) := by
  let C := ENNReal.ofReal ((R ^ d)⁻¹) * gaussianFloor d 0
  let L := gaussianFloor d (τ * R) * ENNReal.ofReal ((g * R) ^ 2)
  let T := C * (discardedTracking σ a (κ * R) p / L)
  let Q := receiverMass p W (receiverTail (v * R)) (referenceDensity d R)
  have hQ : Q ≠ ⊤ := ne_top_of_le_ne_top (measure_ne_top (sourceLaw d R) W) <| by
    rw [← observationMass_reference hR hW]
    exact receiverMass_le_observationMass p W _ _
  have hL : L ≠ 0 := mul_ne_zero (gaussianFloor_ne_zero d _)
    (ENNReal.ofReal_pos.mpr (sq_pos_of_pos (mul_pos hg hR))).ne'
  have hT' : T ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
    (ENNReal.div_ne_top hT hL)
  have h := drop_tracking_bound σ a (κ * R) (v * R) (g * R) (τ * R) p (mul_pos hg hR)
    hA hI hW hAI hD (fun m hm => by rw [← add_mul]; exact hgap m hm) hdist
    (measurable_referenceDensity d R) (fun y _ => referenceDensity_le d R y)
  rw [observationMass_reference hR hW] at h
  change senderLaw σ p A * sourceLaw d R W ≤ sourceLaw d σ I * Q + T at h
  have hI' := ENNReal.mul_ne_top (measure_ne_top (sourceLaw d σ) I) hQ
  have h' := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hI', hT'⟩) h
  rw [ENNReal.toReal_add hI' hT', ENNReal.toReal_mul, ENNReal.toReal_mul] at h'
  have hcost : T.toReal ≤ K / g ^ 2 * (senderLaw σ p).real (discarded a (κ * R)) * (t ^ (1 - τ ^ 2) / R ^ d) := by
    simp only [T, L, ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_ofReal (sq_nonneg _)]
    calc
      _ ≤ C.toReal * (K * (senderLaw σ p).real (discarded a (κ * R)) * t * R ^ 2 /
          ((gaussianFloor d (τ * R)).toReal * (g * R) ^ 2)) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right htrack (by positivity)) ENNReal.toReal_nonneg
      _ = _ := by
        change (ENNReal.ofReal ((R ^ d)⁻¹) * gaussianFloor d 0).toReal * _ = _
        rw [scale_ratio hR ht hg hscale]
        ring
  exact h'.trans (add_le_add le_rfl hcost)

/-- Algebraic consequence of the two localized estimates. Here `α = 1 - (r + 2z)^2`,
    `β = 1 - τ^2`, and `ξ` is a valid source probability exponent. -/
theorem observation_le_of_power_bounds {t q qA qI Q M C₁ C₂ C₃ C₄ η ξ α β v : ℝ}
    (ht : 0 < t) (hq : 0 < q) (hη : 0 < η) (hM : 0 ≤ M) (hQ : 0 ≤ Q)
    (hA : η * q * t ^ v ≤ qA) (hI : qI ≤ C₁ * t ^ ξ) (hC₁ : 0 ≤ C₁)
    (hlocal : Q ≤ q * (C₂ + C₃ * t ^ α)) (hdrop : qA * M ≤ qI * Q + C₄ * q * t ^ β) :
    M ≤ C₁ / η * (C₂ * t ^ (ξ - v) + C₃ * t ^ (ξ + α - v)) + C₄ / η * t ^ (β - v) := by
  have htV := Real.rpow_pos_of_pos ht v
  have hd : 0 < η * q * t ^ v := by positivity
  have h : M ≤ (q * (C₁ * t ^ ξ * (C₂ + C₃ * t ^ α) + C₄ * t ^ β)) / (η * q * t ^ v) := by
    apply (le_div_iff₀ hd).mpr
    calc
      _ = η * q * t ^ v * M := mul_comm _ _
      _ ≤ qA * M := mul_le_mul_of_nonneg_right hA hM
      _ ≤ _ := hdrop
      _ ≤ (C₁ * t ^ ξ) * (q * (C₂ + C₃ * t ^ α)) + C₄ * q * t ^ β :=
        add_le_add ((mul_le_mul_of_nonneg_right hI hQ).trans
          (mul_le_mul_of_nonneg_left hlocal (by positivity))) le_rfl
      _ = _ := by ring
  refine h.trans_eq ?_
  simp only [Real.rpow_sub ht, Real.rpow_add ht]
  field_simp [hq.ne', hη.ne', htV.ne']

/-- If the three residual powers are positive, the reference mass of the observation
    box tends to zero. This also permits a sender box of size `q * t ^ v`. -/
theorem observation_tendsto_zero_of_power_bounds {ι : Type*} {l : Filter ι}
    {t q qA qI Q M : ι → ℝ} {C₁ C₂ C₃ C₄ η ξ α β v : ℝ}
    (ht : Tendsto t l (𝓝 0)) (hη : 0 < η) (hC₁ : 0 ≤ C₁)
    (hξ : 0 < ξ - v) (hα : 0 < ξ + α - v) (hβ : 0 < β - v)
    (h : ∀ᶠ n in l, 0 < t n ∧ 0 < q n ∧ 0 ≤ M n ∧ 0 ≤ Q n ∧
      η * q n * t n ^ v ≤ qA n ∧ qI n ≤ C₁ * t n ^ ξ ∧
      Q n ≤ q n * (C₂ + C₃ * t n ^ α) ∧ qA n * M n ≤ qI n * Q n + C₄ * q n * t n ^ β) :
    Tendsto M l (𝓝 0) := by
  have hpow {e : ℝ} (he : 0 < e) : Tendsto (fun n => t n ^ e) l (𝓝 0) := by
    simpa only [Real.zero_rpow he.ne', Function.comp_def] using
      (Real.continuousAt_rpow_const 0 e (Or.inr he.le)).tendsto.comp ht
  have hupper : Tendsto (fun n => C₁ / η * (C₂ * t n ^ (ξ - v) + C₃ * t n ^ (ξ + α - v)) +
        C₄ / η * t n ^ (β - v)) l (𝓝 0) := by
    simpa only [mul_zero, add_zero] using
      ((((hpow hξ).const_mul C₂).add ((hpow hα).const_mul C₃)).const_mul (C₁ / η)).add
        ((hpow hβ).const_mul (C₄ / η))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper (h.mono fun _ hn => hn.2.2.1) ?_
  filter_upwards [h] with n ⟨htn, hqn, hMn, hQn, hAn, hIn, hloc, hdrop⟩
  exact observation_le_of_power_bounds htn hqn hη hMn hQn hAn hIn hC₁ hloc hdrop

/-- A fixed nonempty scaled observation box is incompatible with the strict
    exponent conditions in the localization and dropping estimates. -/
theorem no_rescaled_open_box_of_power_bounds {ι : Type*} {l : Filter ι} [l.NeBot]
    {t R q qA qI Q : ι → ℝ} {C₁ C₂ C₃ C₄ η ξ α β v : ℝ} {W : Set (Signal d)}
    (hW : IsOpen W) (hne : W.Nonempty) (ht : Tendsto t l (𝓝 0)) (hR : ∀ᶠ n in l, 0 < R n)
    (hη : 0 < η) (hC₁ : 0 ≤ C₁) (hξ : 0 < ξ - v) (hα : 0 < ξ + α - v) (hβ : 0 < β - v)
    (h : ∀ᶠ n in l, 0 < t n ∧ 0 < q n ∧ 0 ≤ Q n ∧ η * q n * t n ^ v ≤ qA n ∧ qI n ≤ C₁ * t n ^ ξ ∧
      Q n ≤ q n * (C₂ + C₃ * t n ^ α) ∧ qA n * (sourceLaw d (R n)).real
        ((fun y : Signal d => (R n)⁻¹ • y) ⁻¹' W) ≤ qI n * Q n + C₄ * q n * t n ^ β) : False := by
  apply rescaled_open_box_not_tendsto_zero hR hW hne
  apply observation_tendsto_zero_of_power_bounds ht hη hC₁ hξ hα hβ
  filter_upwards [h] with n ⟨htn, hqn, hQn, hAn, hIn, hloc, hdrop⟩
  exact ⟨htn, hqn, ENNReal.toReal_nonneg, hQn, hAn, hIn, hloc, hdrop⟩

end Journal.Localization

#print axioms Journal.Localization.sourceLaw_eq_referenceDensity
#print axioms Journal.Localization.observationScale_tendsto_atTop
#print axioms Journal.Localization.source_box_mass_le
#print axioms Journal.Localization.sourceTail_at_scale_le
#print axioms Journal.Localization.local_at_scale
#print axioms Journal.Localization.drop_tracking_at_scale
#print axioms Journal.Localization.observation_tendsto_zero_of_power_bounds
#print axioms Journal.Localization.rescaled_open_box_not_tendsto_zero
#print axioms Journal.Localization.no_rescaled_open_box_of_power_bounds
