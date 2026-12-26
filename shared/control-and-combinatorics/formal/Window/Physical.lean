import Window.Geometry
import ClassicalAchieve.Tracking
import Threshold.PhysicalScalar

namespace Journal.Window

open Journal.Gaussian Journal.Gaussian.Threshold MeasureTheory Set
open Journal.ClassicalAchieve (atom atom_measurable)
open scoped ENNReal RealInnerProductSpace

noncomputable section

variable {d : ℕ}

/-- Original tracking cost restricted to the given source event and
observation window. -/
def rareTrackingOn (σ : ℝ) (p : DeterministicPolicy d) (S W : Set (Signal d)) : ℝ≥0∞ :=
  ∫⁻ q in {q : Transcript d | q.1.1 ∈ S ∧ q.1.2 ∈ W},
    ENNReal.ofReal (‖q.2.1 - q.2.2‖ ^ 2) ∂actualLaw σ p.toNonSignaling

private def centralIntegrand (p : DeterministicPolicy d) (y : Signal d) : ℝ≥0∞ :=
  noiseLikelihood y * ENNReal.ofReal (‖p.receiver y‖ ^ 2)

/-- The central cost allocated to this window, with the unshifted unit
Gaussian as reference density. -/
def centralTrackingOn (p : DeterministicPolicy d) (W : Set (Signal d)) : ℝ≥0∞ :=
  ∫⁻ y in W, centralIntegrand p y

/-- The physical window overlap for a mode with actual source mass P. -/
def modeOverlapOn (P : ℝ) (c : Signal d) (W : Set (Signal d)) : ℝ≥0∞ :=
  ∫⁻ y in W, ENNReal.ofReal
    (overlapFactor (noiseLikelihood y).toReal (P * (noiseLikelihood (y - c)).toReal))

theorem rareTrackingOn_source_observation (σ : ℝ) (p : DeterministicPolicy d)
    {S W : Set (Signal d)} (hS : MeasurableSet S) (hW : MeasurableSet W) :
    rareTrackingOn σ p S W =
      ∫⁻ x in S, ∫⁻ y in W, atom y (p.sender x) (p.receiver y) ∂volume ∂sourceLaw d σ := by
  classical
  let E : Set (Transcript d) := {q | q.1.1 ∈ S ∧ q.1.2 ∈ W}
  let f : Transcript d → ℝ≥0∞ := fun q => ENNReal.ofReal (‖q.2.1 - q.2.2‖ ^ 2)
  have hE : MeasurableSet E := (hS.preimage (measurable_fst.comp measurable_fst)).inter
    (hW.preimage (measurable_snd.comp measurable_fst))
  have hf : Measurable f := by unfold f; fun_prop
  change (∫⁻ q in E, f q ∂actualLaw σ p.toNonSignaling) = _
  rw [← lintegral_indicator hE, p.actualLaw_lintegral σ (hf.indicator hE), ← lintegral_indicator hS]
  refine lintegral_congr fun x => ?_
  by_cases hx : x ∈ S
  · rw [indicator_of_mem hx, ← lintegral_indicator hW]
    refine lintegral_congr fun y => ?_
    by_cases hy : y ∈ W
    · rw [indicator_of_mem hy,
        indicator_of_mem (show ((x, y), (p.sender x, p.receiver y)) ∈ E from ⟨hx, hy⟩)]
      rfl
    · rw [indicator_of_notMem hy,
        indicator_of_notMem (show ((x, y), (p.sender x, p.receiver y)) ∉ E from fun he => hy he.2),
        mul_zero]
  · rw [indicator_of_notMem hx, ← lintegral_zero]
    refine lintegral_congr fun y => ?_
    rw [indicator_of_notMem (show ((x, y), (p.sender x, p.receiver y)) ∉ E from fun he => hx he.1),
      mul_zero]

/-- The same cost as an integral over the original source and independent
standard Gaussian channel noise. -/
theorem rareTrackingOn_source_noise (σ : ℝ) (p : DeterministicPolicy d)
    {S W : Set (Signal d)} (hS : MeasurableSet S) (hW : MeasurableSet W) :
    rareTrackingOn σ p S W = ∫⁻ x in S, ∫⁻ n,
      W.indicator (fun y => ENNReal.ofReal (‖p.sender x - p.receiver y‖ ^ 2))
        (n + p.sender x) ∂sourceLaw d 1 ∂sourceLaw d σ := by
  classical
  rw [rareTrackingOn_source_observation σ p hS hW]
  refine lintegral_congr fun x => ?_
  let f := W.indicator (fun y => ENNReal.ofReal (‖p.sender x - p.receiver y‖ ^ 2))
  have hf : Measurable f :=
    ((measurable_const.sub p.receiver_measurable).norm.pow_const 2).ennreal_ofReal.indicator hW
  have hfn : Measurable (fun n => f (n + p.sender x)) :=
    hf.comp (measurable_id.add measurable_const)
  change (∫⁻ y in W, atom y (p.sender x) (p.receiver y)) = ∫⁻ n, f (n + p.sender x) ∂sourceLaw d 1
  rw [physical_noise_test hfn, ← lintegral_indicator hW,
    ← lintegral_sub_right_eq_self (μ := volume) (fun n => noiseLikelihood n * f (n + p.sender x))
      (p.sender x)]
  refine lintegral_congr fun y => ?_
  simp only [sub_add_cancel]
  by_cases hy : y ∈ W
  · rw [indicator_of_mem hy]
    unfold f
    rw [indicator_of_mem hy]
    rfl
  · rw [indicator_of_notMem hy]
    unfold f
    rw [indicator_of_notMem hy, mul_zero]

theorem rareTrackingOn_observation (σ : ℝ) (p : DeterministicPolicy d)
    {S W : Set (Signal d)} (hS : MeasurableSet S) (hW : MeasurableSet W) :
    rareTrackingOn σ p S W =
      ∫⁻ y in W, ∫⁻ x in S, atom y (p.sender x) (p.receiver y) ∂sourceLaw d σ := by
  rw [rareTrackingOn_source_observation σ p hS hW]
  exact lintegral_lintegral_swap (atom_measurable measurable_snd
    (p.sender_measurable.comp measurable_fst)
    (p.receiver_measurable.comp measurable_snd)).aemeasurable

private theorem cast_likelihood (x : Signal d) :
    ENNReal.ofReal (noiseLikelihood x).toReal = noiseLikelihood x :=
  ENNReal.ofReal_toReal ENNReal.ofReal_ne_top

private theorem centralIntegrand_measurable (p : DeterministicPolicy d) :
    Measurable (centralIntegrand p) :=
  (noiseLikelihood_measurable d).mul (p.receiver_measurable.norm.pow_const 2).ennreal_ofReal

/-- The overlap bound with an optional central coefficient w. Both losses
supply the common coefficient min w (likelihoodFactor L δ). -/
theorem window_loss_lower_weighted (σ : ℝ) (p : DeterministicPolicy d)
    {S W : Set (Signal d)} (hS : MeasurableSet S) (hW : MeasurableSet W)
    {e : Signal d} (he : ‖e‖ = 1) {H δ L w : ℝ} (hδ : δ ≤ H) (hw : 0 ≤ w)
    (hmode : ∀ x ∈ S, ‖p.sender x - H • e‖ ≤ δ)
    (hwindow : ∀ y ∈ W, ‖y - H • e‖ ≤ L) :
    ENNReal.ofReal (min w (likelihoodFactor L δ) * (H - δ) ^ 2) *
      modeOverlapOn ((sourceLaw d σ).real S) (H • e) W ≤
      ENNReal.ofReal w * centralTrackingOn p W + rareTrackingOn σ p S W := by
  classical
  let μ := sourceLaw d σ
  let P := μ.real S
  let c := H • e
  let a := H - δ
  let k := min w (likelihoodFactor L δ)
  let O := fun y => ENNReal.ofReal
    (overlapFactor (noiseLikelihood y).toReal (P * (noiseLikelihood (y - c)).toReal))
  have hk : 0 ≤ k := le_min hw (likelihoodFactor_pos L δ).le
  have hP : 0 ≤ P := measureReal_nonneg
  have hcost (y : Signal d) (hy : y ∈ W) :
      ENNReal.ofReal (k * a ^ 2) * O y ≤
        ENNReal.ofReal w * centralIntegrand p y +
          ∫⁻ x in S, atom y (p.sender x) (p.receiver y) ∂μ := by
    let A := (noiseLikelihood y).toReal
    let g := (noiseLikelihood (y - c)).toReal
    let B := P * g
    let v := clippedProjection e a (p.receiver y)
    have hA : 0 ≤ A := ENNReal.toReal_nonneg
    have hg : 0 ≤ g := ENNReal.toReal_nonneg
    have hB : 0 ≤ B := mul_nonneg hP hg
    have hcentral : ENNReal.ofReal (k * (A * v ^ 2)) ≤ ENNReal.ofReal w * centralIntegrand p y := by
      unfold centralIntegrand
      rw [← cast_likelihood y, ← ENNReal.ofReal_mul hA, ← ENNReal.ofReal_mul hw]
      exact ENNReal.ofReal_le_ofReal
        (mul_le_mul (min_le_left _ _) (mul_le_mul_of_nonneg_left
          (clippedProjection_sq_le he (sub_nonneg.mpr hδ) _) hA) (by positivity) hw)
    have hrare : ENNReal.ofReal (k * (B * (a - v) ^ 2)) ≤
        ∫⁻ x in S, atom y (p.sender x) (p.receiver y) ∂μ := by
      calc
        _ = ENNReal.ofReal (k * g * (a - v) ^ 2) * μ S := by
          rw [← ENNReal.ofReal_toReal (measure_ne_top μ S),
            ← ENNReal.ofReal_mul (by positivity : 0 ≤ k * g * (a - v) ^ 2)]
          congr 1
          unfold B P Measure.real
          ring
        _ = ∫⁻ x in S, ENNReal.ofReal (k * g * (a - v) ^ 2) ∂μ := by
          rw [lintegral_const, Measure.restrict_apply_univ]
        _ ≤ _ := by
          refine setLIntegral_mono' hS fun x hx => ?_
          rw [atom, ENNReal.ofReal_mul (mul_nonneg hk hg), ENNReal.ofReal_mul hk, cast_likelihood]
          exact mul_le_mul'
            ((mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (min_le_right w _)) zero_le).trans
              (likelihood_shift_lower (hwindow y hy) (hmode x hx)))
            (ENNReal.ofReal_le_ofReal (clippedProjection_tracking_sq_le he (hmode x hx) _))
    change ENNReal.ofReal (k * a ^ 2) * ENNReal.ofReal (overlapFactor A B) ≤ _
    rw [← ENNReal.ofReal_mul (mul_nonneg hk (sq_nonneg _)), mul_assoc k (a ^ 2)]
    calc
      _ ≤ ENNReal.ofReal (k * (A * v ^ 2 + B * (a - v) ^ 2)) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (twoQuadraticLosses_ge hA hB a v) hk)
      _ = ENNReal.ofReal (k * (A * v ^ 2)) + ENNReal.ofReal (k * (B * (a - v) ^ 2)) := by
        rw [mul_add, ENNReal.ofReal_add (by positivity) (by positivity)]
      _ ≤ _ := add_le_add hcentral hrare
  rw [rareTrackingOn_observation σ p hS hW]
  change ENNReal.ofReal (k * a ^ 2) * (∫⁻ y in W, O y) ≤ _
  calc
    _ = ∫⁻ y in W, ENNReal.ofReal (k * a ^ 2) * O y :=
      (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
    _ ≤ ∫⁻ y in W, ENNReal.ofReal w * centralIntegrand p y +
        ∫⁻ x in S, atom y (p.sender x) (p.receiver y) ∂μ := setLIntegral_mono' hW hcost
    _ = _ := by
      have hm : Measurable (fun y => ENNReal.ofReal w * centralIntegrand p y) :=
        measurable_const.mul (centralIntegrand_measurable p)
      rw [lintegral_add_left hm, lintegral_const_mul _ (centralIntegrand_measurable p)]
      rfl

/-- The original window test with full central weight. -/
theorem window_loss_lower (σ : ℝ) (p : DeterministicPolicy d)
    {S W : Set (Signal d)} (hS : MeasurableSet S) (hW : MeasurableSet W)
    {e : Signal d} (he : ‖e‖ = 1) {H δ L : ℝ} (hδ : δ ≤ H) (hδ₀ : 0 ≤ δ) (hL : 0 ≤ L)
    (hmode : ∀ x ∈ S, ‖p.sender x - H • e‖ ≤ δ)
    (hwindow : ∀ y ∈ W, ‖y - H • e‖ ≤ L) :
    ENNReal.ofReal (likelihoodFactor L δ * (H - δ) ^ 2) *
      modeOverlapOn ((sourceLaw d σ).real S) (H • e) W ≤
      centralTrackingOn p W + rareTrackingOn σ p S W := by
  simpa only [min_eq_right (likelihoodFactor_le_one hL hδ₀), ENNReal.ofReal_one, one_mul] using
    window_loss_lower_weighted σ p hS hW he hδ (w := 1) zero_le_one hmode hwindow

/-- The physical test at radius t^ζ and window distance at most K R. -/
theorem window_loss_lower_at_scale (σ : ℝ) (p : DeterministicPolicy d)
    {S W : Set (Signal d)} (hS : MeasurableSet S) (hW : MeasurableSet W)
    {e : Signal d} (he : ‖e‖ = 1) {t ζ H K : ℝ} (ht : 0 < t) (hK : 0 ≤ K)
    (hH : t ^ ζ ≤ H) (hmode : ∀ x ∈ S, ‖p.sender x - H • e‖ ≤ t ^ ζ)
    (hwindow : ∀ y ∈ W, ‖y - H • e‖ ≤ K * observationScale t) :
    ENNReal.ofReal (likelihoodFactor (K * observationScale t) (t ^ ζ) * (H - t ^ ζ) ^ 2) *
      modeOverlapOn ((sourceLaw d σ).real S) (H • e) W ≤
      centralTrackingOn p W + rareTrackingOn σ p S W :=
  window_loss_lower σ p hS hW he hH (Real.rpow_nonneg ht.le _)
    (mul_nonneg hK (Real.sqrt_nonneg _)) hmode hwindow

/-- The manuscript's window with parallel midpoint Y, parallel half-width b,
and transverse radius r. -/
def crossoverWindow (e : Signal d) (Y b r : ℝ) : Set (Signal d) :=
  {y | |⟪e, y⟫ - Y| ≤ b ∧ ‖y - ⟪e, y⟫ • e‖ ≤ r}

theorem crossoverWindow_measurable (e : Signal d) (Y b r : ℝ) :
    MeasurableSet (crossoverWindow e Y b r) := by
  have h : Continuous (fun y : Signal d => ⟪e, y⟫) := by fun_prop
  have hp : Continuous (fun y : Signal d => y - ⟪e, y⟫ • e) := by fun_prop
  exact (measurableSet_le (h.sub continuous_const).abs.measurable measurable_const).inter
    (measurableSet_le hp.norm.measurable measurable_const)

theorem crossoverWindow_distance {e y : Signal d} (he : ‖e‖ = 1) {Y b r : ℝ}
    (hy : y ∈ crossoverWindow e Y b r) (H : ℝ) :
    ‖y - H • e‖ ≤ |Y - H| + b + r := by
  have hpar : |⟪e, y⟫ - Y| ≤ b := hy.1
  have hperp : ‖y - ⟪e, y⟫ • e‖ ≤ r := hy.2
  rw [show y - H • e = (y - ⟪e, y⟫ • e) + (⟪e, y⟫ - H) • e by rw [sub_smul]; abel]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs, he, mul_one]
  linarith only [hpar, hperp, abs_sub_le ⟪e, y⟫ Y H]

/-- The uniform physical overlap bound on the specified parallel/transverse
window, with the distance parameter computed from its geometry. -/
theorem window_loss_lower_crossover (σ : ℝ) (p : DeterministicPolicy d)
    {S : Set (Signal d)} (hS : MeasurableSet S)
    {e : Signal d} (he : ‖e‖ = 1) {H δ : ℝ} (hδ : 0 ≤ δ) (hH : δ ≤ H)
    (Y : ℝ) {b r : ℝ} (hb : 0 ≤ b) (hr : 0 ≤ r)
    (hmode : ∀ x ∈ S, ‖p.sender x - H • e‖ ≤ δ) :
    let W := crossoverWindow e Y b r
    let L := |Y - H| + b + r
    ENNReal.ofReal (likelihoodFactor L δ * (H - δ) ^ 2) *
      modeOverlapOn ((sourceLaw d σ).real S) (H • e) W ≤
      centralTrackingOn p W + rareTrackingOn σ p S W :=
  window_loss_lower σ p hS (crossoverWindow_measurable e Y b r) he hH hδ
    (add_nonneg (add_nonneg (abs_nonneg _) hb) hr) hmode
    (fun _ hy => crossoverWindow_distance he hy H)
#print axioms rareTrackingOn_source_noise
#print axioms window_loss_lower_weighted
#print axioms window_loss_lower

end
end Journal.Window
