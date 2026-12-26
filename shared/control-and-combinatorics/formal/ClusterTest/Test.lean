import Gaussian.QuantumValueFinite
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.MeasureTheory.Measure.OpenPos

namespace Journal.ClusterTest

open Journal.Gaussian MeasureTheory Set
open scoped ENNReal

noncomputable section

variable {d : ℕ}

/-- Tracking cost on a source event, under the original physical transcript law. -/
def trackingOn (σ : ℝ) (p : DeterministicPolicy d) (A : Set (Signal d)) : ℝ≥0∞ :=
  ∫⁻ q in {q : Transcript d | q.1.1 ∈ A},
    ENNReal.ofReal (‖q.2.1 - q.2.2‖ ^ 2) ∂actualLaw σ p.toNonSignaling

private def lossDensity (p : DeterministicPolicy d) (x y : Signal d) : ℝ≥0∞ :=
  noiseLikelihood (y - p.sender x) * ENNReal.ofReal (‖p.sender x - p.receiver y‖ ^ 2)

private theorem lossDensity_measurable (p : DeterministicPolicy d) :
    Measurable (fun q : Signal d × Signal d => lossDensity p q.1 q.2) := by
  exact ((noiseLikelihood_measurable d).comp
    (measurable_snd.sub (p.sender_measurable.comp measurable_fst))).mul
    (((p.sender_measurable.comp measurable_fst).sub
      (p.receiver_measurable.comp measurable_snd)).norm.pow_const 2).ennreal_ofReal

private theorem trackingOn_observation (σ : ℝ) (p : DeterministicPolicy d)
    {A : Set (Signal d)} (hA : MeasurableSet A) :
    trackingOn σ p A = ∫⁻ y, ∫⁻ x in A, lossDensity p x y ∂sourceLaw d σ := by
  classical
  let S : Set (Transcript d) := {q | q.1.1 ∈ A}
  let f : Transcript d → ℝ≥0∞ := fun q => ENNReal.ofReal (‖q.2.1 - q.2.2‖ ^ 2)
  have hS : MeasurableSet S := hA.preimage (measurable_fst.comp measurable_fst)
  have hf : Measurable f := by unfold f; fun_prop
  change (∫⁻ q in S, f q ∂actualLaw σ p.toNonSignaling) = _
  rw [← lintegral_indicator hS, p.actualLaw_lintegral σ (hf.indicator hS)]
  calc
    _ = ∫⁻ x in A, ∫⁻ y, lossDensity p x y ∂volume ∂sourceLaw d σ := by
      rw [← lintegral_indicator hA]
      refine lintegral_congr fun x => ?_
      by_cases hx : x ∈ A
      · rw [indicator_of_mem hx]
        refine lintegral_congr fun y => ?_
        rw [indicator_of_mem (show ((x, y), (p.sender x, p.receiver y)) ∈ S from hx)]
        rfl
      · rw [indicator_of_notMem hx, ← lintegral_zero]
        refine lintegral_congr fun y => ?_
        rw [indicator_of_notMem (show ((x, y), (p.sender x, p.receiver y)) ∉ S from hx), mul_zero]
    _ = _ := lintegral_lintegral_swap (lossDensity_measurable p).aemeasurable

private def unitVolume (d : ℕ) : ℝ := volume.real (Metric.ball (0 : Signal d) 1)

private theorem unitVolume_finite (d : ℕ) : volume (Metric.ball (0 : Signal d) 1) ≠ ⊤ :=
  ne_top_of_le_ne_top (isCompact_closedBall (0 : Signal d) 1).measure_ne_top
    (measure_mono Metric.ball_subset_closedBall)

private theorem unitVolume_pos (d : ℕ) : 0 < unitVolume d :=
  ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 one_pos).ne' (unitVolume_finite d)

private theorem volume_unit_ball (a : Signal d) :
    volume (Metric.ball a 1) = ENNReal.ofReal (unitVolume d) := by
  have hball : (fun x : Signal d => x + a) ⁻¹' Metric.ball a 1 = Metric.ball 0 1 := by
    ext x
    simp [Metric.mem_ball, dist_eq_norm]
  rw [unitVolume, measureReal_def, ENNReal.ofReal_toReal (unitVolume_finite d),
    ← measure_preimage_add_right volume a (Metric.ball a 1), hball]

/-- The unit observation ball's volume divided by four times the Gaussian normalizer. -/
def testConstant (d : ℕ) : ℝ := unitVolume d / (4 * Real.sqrt (2 * Real.pi) ^ d)

theorem testConstant_pos (d : ℕ) : 0 < testConstant d := by
  unfold testConstant
  exact div_pos (unitVolume_pos d) (by positivity)

private theorem likelihood_lower (u : Signal d) {L : ℝ} (hu : ‖u‖ ≤ L) :
    ENNReal.ofReal (Real.exp (-(L ^ 2) / 2) / Real.sqrt (2 * Real.pi) ^ d) ≤
      noiseLikelihood u := by
  have hs := pow_le_pow_left₀ (norm_nonneg u) hu 2
  unfold noiseLikelihood
  exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
    (Real.exp_le_exp.mpr (by linarith)) (by positivity))

/-- Two source cells with intermediate centre separation force a tracking cost
on their union, independently of the deterministic receiver. -/
theorem intermediate_tracking_lower (σ : ℝ) (p : DeterministicPolicy d)
    {A B : Set (Signal d)} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (a b : Signal d) {R ε ρ : ℝ} (hR : 0 ≤ R) (hρ : 2 * ρ ≤ ε)
    (ha : ∀ x ∈ A, dist (p.sender x) a ≤ ρ * R)
    (hb : ∀ x ∈ B, dist (p.sender x) b ≤ ρ * R)
    (hnear : ε * R ≤ dist a b) (hfar : dist a b ≤ (2 - ε) * R) :
    min (sourceLaw d σ A) (sourceLaw d σ B) *
      ENNReal.ofReal (testConstant d * Real.exp (-(((1 - ε / 2 + ρ) * R + 1) ^ 2) / 2) *
        ((ε - 2 * ρ) * R) ^ 2) ≤ trackingOn σ p (A ∪ B) := by
  classical
  let m := midpoint ℝ a b
  let W := Metric.ball m 1
  let L := (1 - ε / 2 + ρ) * R + 1
  let D := (ε - 2 * ρ) * R / 2
  let K := Real.exp (-(L ^ 2) / 2) / Real.sqrt (2 * Real.pi) ^ d * D ^ 2
  let M := min (sourceLaw d σ A) (sourceLaw d σ B)
  have hK : 0 ≤ K := by unfold K; positivity
  have hD : 0 ≤ D := div_nonneg (mul_nonneg (sub_nonneg.mpr hρ) hR) (by norm_num)
  have hhalf : dist a b / 2 ≤ (1 - ε / 2) * R := by linarith only [hfar]
  have hma : dist m a ≤ (1 - ε / 2) * R := by
    rw [show dist m a = dist a b / 2 by norm_num [m, dist_midpoint_left, div_eq_mul_inv, mul_comm]]
    exact hhalf
  have hmb : dist m b ≤ (1 - ε / 2) * R := by
    rw [show dist m b = dist a b / 2 by norm_num [m, dist_midpoint_right, div_eq_mul_inv, mul_comm]]
    exact hhalf
  have hlocal (C : Set (Signal d)) (hC : MeasurableSet C) (hsub : C ⊆ A ∪ B)
      (c : Signal d) (hc : dist m c ≤ (1 - ε / 2) * R)
      (hcells : ∀ x ∈ C, dist (p.sender x) c ≤ ρ * R)
      (y : Signal d) (hy : y ∈ W) (hdec : ε * R / 2 ≤ dist c (p.receiver y))
      (hmass : M ≤ sourceLaw d σ C) :
      ENNReal.ofReal K * M ≤ ∫⁻ x in A ∪ B, lossDensity p x y ∂sourceLaw d σ := by
    have hpt (x : Signal d) (hx : x ∈ C) : ENNReal.ofReal K ≤ lossDensity p x y := by
      have hy' : dist y m ≤ 1 := le_of_lt hy
      have hx' := hcells x hx
      have hnoise : ‖y - p.sender x‖ ≤ L := by
        rw [← dist_eq_norm]
        have h₁ := dist_triangle y m (p.sender x)
        have h₂ := dist_triangle m c (p.sender x)
        rw [dist_comm c (p.sender x)] at h₂
        dsimp [L]
        linarith only [h₁, h₂, hy', hc, hx']
      have herr : D ≤ ‖p.sender x - p.receiver y‖ := by
        rw [← dist_eq_norm]
        have h₁ := dist_triangle c (p.sender x) (p.receiver y)
        rw [dist_comm c (p.sender x)] at h₁
        dsimp [D]
        linarith only [hdec, hx', h₁]
      unfold K lossDensity
      rw [ENNReal.ofReal_mul (by positivity)]
      exact mul_le_mul' (likelihood_lower _ hnoise)
        (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hD herr 2))
    calc
      _ ≤ ENNReal.ofReal K * sourceLaw d σ C := mul_le_mul_of_nonneg_left hmass zero_le
      _ = ∫⁻ x in C, ENNReal.ofReal K ∂sourceLaw d σ := by
        rw [lintegral_const, Measure.restrict_apply_univ]
      _ ≤ ∫⁻ x in C, lossDensity p x y ∂sourceLaw d σ := setLIntegral_mono' hC hpt
      _ ≤ _ := lintegral_mono_set hsub
  have hobs (y : Signal d) (hy : y ∈ W) :
      ENNReal.ofReal K * M ≤ ∫⁻ x in A ∪ B, lossDensity p x y ∂sourceLaw d σ := by
    by_cases hd : ε * R / 2 ≤ dist a (p.receiver y)
    · exact hlocal A hA subset_union_left a hma ha y hy hd (min_le_left _ _)
    · have hbd : ε * R / 2 ≤ dist b (p.receiver y) := by
        have htri := dist_triangle a (p.receiver y) b
        rw [dist_comm (p.receiver y) b] at htri
        linarith only [hnear, lt_of_not_ge hd, htri]
      exact hlocal B hB subset_union_right b hmb hb y hy hbd (min_le_right _ _)
  rw [trackingOn_observation σ p (hA.union hB)]
  calc
    _ = (ENNReal.ofReal K * M) * volume W := by
      rw [volume_unit_ball, mul_comm (ENNReal.ofReal K) M,
        mul_assoc M (ENNReal.ofReal K) (ENNReal.ofReal (unitVolume d)), ← ENNReal.ofReal_mul hK]
      congr 1
      congr 1
      unfold K D L testConstant
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    _ = ∫⁻ y in W, ENNReal.ofReal K * M ∂volume := by
      rw [lintegral_const, Measure.restrict_apply_univ]
    _ ≤ ∫⁻ y in W, ∫⁻ x in A ∪ B, lossDensity p x y ∂sourceLaw d σ :=
      setLIntegral_mono' Metric.isOpen_ball.measurableSet hobs
    _ ≤ _ := lintegral_mono' Measure.restrict_le_self le_rfl

#print axioms intermediate_tracking_lower

end
end Journal.ClusterTest
