import Threshold.Profiles
import Threshold.Optimization
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

namespace Journal.Gaussian.Threshold

open Filter MeasureTheory Set
open scoped Topology

theorem overlap_homogeneous {l a b : ℝ} (hl : 0 < l) (ha : 0 < a) (hb : 0 < b) :
    overlapFactor (l * a) (l * b) = l * overlapFactor a b := by
  unfold overlapFactor
  have hs : 0 < l * a + l * b := add_pos (mul_pos hl ha) (mul_pos hl hb)
  field_simp [hs.ne', (add_pos ha hb).ne']

theorem overlap_monotone {a b x y : ℝ} (ha : 0 < a) (hb : 0 < b) (hx : a ≤ x) (hy : b ≤ y) :
    overlapFactor a b ≤ overlapFactor x y := by
  have oneSide {A B C : ℝ} (hA : 0 < A) (hB : 0 < B) (hC : A ≤ C) :
      overlapFactor A B ≤ overlapFactor C B := by
    unfold overlapFactor
    rw [div_le_div_iff₀ (add_pos hA hB) (add_pos (hA.trans_le hC) hB)]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hC) (sq_nonneg B)]
  have swap (u v : ℝ) : overlapFactor u v = overlapFactor v u := by
    simp [overlapFactor, mul_comm, add_comm]
  refine (oneSide ha hb hx).trans ?_
  rw [swap x b, swap x y]
  exact oneSide hb (ha.trans_le hx) hy

theorem continuous_overlap {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hp : ∀ x, 0 < f x + g x) : Continuous (fun x => overlapFactor (f x) (g x)) :=
  (hf.mul hg).div (hf.add hg) (fun x => (hp x).ne')

noncomputable def crossoverCenter (σ s z : ℝ) : ℝ :=
  (z - (s + Real.log (phi 0))) / signalRadius σ

noncomputable def crossoverAmplitude (σ s z : ℝ) : ℝ :=
  Real.exp (crossoverPower σ * (s + Real.log (phi 0) - z))

noncomputable def gaussianOverlap (σ R m z x : ℝ) : ℝ :=
  overlapFactor (centralDensity σ R x) (rareDensity σ R m z x)

noncomputable def windowOverlap (σ ε R m z : ℝ) : ℝ :=
  ∫ x in Icc (-(ε * R ^ 2)) (ε * R ^ 2), gaussianOverlap σ R m z x

noncomputable def truncatedKernel (σ W : ℝ) : ℝ :=
  ∫ x in Icc (-W) W, crossoverKernel (crossoverSlope σ) 1 x

theorem crossoverIdeal_central (σ s z w : ℝ) :
    Real.exp (-crossoverSlope σ * (crossoverCenter σ s z + w)) =
      crossoverAmplitude σ s z * Real.exp (-crossoverSlope σ * w) := by
  rw [crossoverAmplitude, ← Real.exp_add]
  congr 1
  unfold crossoverCenter crossoverPower
  ring

theorem crossoverIdeal_rare {σ : ℝ} (hσ : 1 / 2 < σ) (s z w : ℝ) :
    Real.exp (s + Real.log (phi 0) + crossoverCenter σ s z + w - z) =
      crossoverAmplitude σ s z * Real.exp w := by
  rw [crossoverAmplitude, ← Real.exp_add]
  congr 1
  have ha : 0 < signalRadius σ := by linarith [signalRadius_gt_two hσ]
  unfold crossoverCenter crossoverPower crossoverSlope
  field_simp
  ring

theorem gaussianOverlap_nonneg {σ R m z x : ℝ} (hσ : 1 / 2 < σ) (hR : 0 < R) (hm : 0 < m) :
    0 ≤ gaussianOverlap σ R m z x := by
  unfold gaussianOverlap
  rw [centralDensity_eq hσ hR, rareDensity_eq hσ hR]
  exact (overlapFactor_pos (Real.exp_pos _) (mul_pos (mul_pos hm (phi_pos _)) (Real.exp_pos _))).le

theorem gaussianOverlap_continuous {σ R m z : ℝ} (hσ : 1 / 2 < σ) (hR : 0 < R) (hm : 0 < m) :
    Continuous (gaussianOverlap σ R m z) := by
  change Continuous (fun x => overlapFactor (centralDensity σ R x) (rareDensity σ R m z x))
  simp_rw [centralDensity_eq hσ hR, rareDensity_eq hσ hR]
  apply continuous_overlap
  · unfold centralError; fun_prop
  · unfold rareError; fun_prop
  · intro x
    exact add_pos (Real.exp_pos _) (mul_pos (mul_pos hm (phi_pos _)) (Real.exp_pos _))

theorem gaussianOverlap_center_lower {σ R s z w δ : ℝ} (hσ : 1 / 2 < σ) (hR : 0 < R)
    (hc : -δ ≤ centralError σ R (crossoverCenter σ s z + w))
    (hr : -δ ≤ rareError R z (crossoverCenter σ s z + w)) :
    Real.exp (-δ) * crossoverAmplitude σ s z * crossoverKernel (crossoverSlope σ) 1 w ≤
      gaussianOverlap σ R (Real.exp s) z (crossoverCenter σ s z + w) := by
  let u := crossoverCenter σ s z + w
  let l := Real.exp (-δ) * crossoverAmplitude σ s z
  have hl : 0 < l := mul_pos (Real.exp_pos _) (Real.exp_pos _)
  unfold crossoverKernel gaussianOverlap
  rw [one_mul, ← overlap_homogeneous hl (Real.exp_pos _) (Real.exp_pos _)]
  apply overlap_monotone (mul_pos hl (Real.exp_pos _)) (mul_pos hl (Real.exp_pos _))
  · rw [centralDensity_eq hσ hR u, Real.exp_add]
    change l * Real.exp (-crossoverSlope σ * w) ≤
      Real.exp (-crossoverSlope σ * u) * Real.exp (centralError σ R u)
    rw [crossoverIdeal_central]
    calc
      _ = (crossoverAmplitude σ s z * Real.exp (-crossoverSlope σ * w)) * Real.exp (-δ) := by dsimp [l]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hc) (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
  · rw [rareDensity_eq hσ hR (Real.exp s) z]
    have hprep : Real.exp s * phi 0 * Real.exp (u - z + rareError R z u) =
        Real.exp (s + Real.log (phi 0) + crossoverCenter σ s z + w - z) *
          Real.exp (rareError R z u) := by
      rw [show s + Real.log (phi 0) + crossoverCenter σ s z + w - z =
        s + Real.log (phi 0) + (u - z) by dsimp [u]; ring]
      simp only [Real.exp_add, Real.exp_log (phi_pos 0)]
      ring
    rw [hprep, crossoverIdeal_rare hσ]
    calc
      _ = (crossoverAmplitude σ s z * Real.exp w) * Real.exp (-δ) := by dsimp [l]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hr) (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)

theorem windowOverlap_nonneg {σ ε R m z : ℝ} (hσ : 1 / 2 < σ) (hR : 0 < R) (hm : 0 ≤ m) :
    0 ≤ windowOverlap σ ε R m z := by
  rcases hm.eq_or_lt with he | hp
  · subst m
    simp [windowOverlap, gaussianOverlap, rareDensity, overlapFactor]
  · exact setIntegral_nonneg measurableSet_Icc (fun x _ => gaussianOverlap_nonneg hσ hR hp (x := x))

theorem windowOverlap_center_lower {σ ε R s z δ W : ℝ} (hσ : 1 / 2 < σ) (hR : 0 < R)
    (hW : 0 ≤ W) (hw : |crossoverCenter σ s z| + W ≤ ε * R ^ 2)
    (herror : ∀ w ∈ Icc (-W) W,
      -δ ≤ centralError σ R (crossoverCenter σ s z + w) ∧
      -δ ≤ rareError R z (crossoverCenter σ s z + w)) :
    Real.exp (-δ) * crossoverAmplitude σ s z * truncatedKernel σ W ≤
      windowOverlap σ ε R (Real.exp s) z := by
  let d := crossoverCenter σ s z
  let f := gaussianOverlap σ R (Real.exp s) z
  let l := Real.exp (-δ) * crossoverAmplitude σ s z
  have hf : Continuous f := gaussianOverlap_continuous hσ hR (Real.exp_pos s)
  have hcont : Continuous (crossoverKernel (crossoverSlope σ) 1) := by
    unfold crossoverKernel
    exact continuous_overlap (by fun_prop) (by fun_prop) (fun _ => by positivity)
  have hsub : Icc (d + -W) (d + W) ⊆ Icc (-(ε * R ^ 2)) (ε * R ^ 2) := by
    intro x hx
    exact ⟨by linarith [hx.1, neg_abs_le d], by linarith [hx.2, le_abs_self d]⟩
  calc
    _ = ∫ w in Icc (-W) W, l * crossoverKernel (crossoverSlope σ) 1 w := by rw [integral_const_mul]; rfl
    _ ≤ ∫ w in Icc (-W) W, f (d + w) :=
      setIntegral_mono_on (hcont.const_mul l).integrableOn_Icc
        (hf.comp (continuous_const.add continuous_id)).integrableOn_Icc measurableSet_Icc
        (fun w hw => gaussianOverlap_center_lower hσ hR (herror w hw).1 (herror w hw).2)
    _ = ∫ x in Icc (d + -W) (d + W), f x := by
      simp only [integral_Icc_eq_integral_Ioc]
      rw [← intervalIntegral.integral_of_le (show -W ≤ W by linarith),
        ← intervalIntegral.integral_of_le (show d + -W ≤ d + W by linarith),
        intervalIntegral.integral_comp_add_left]
    _ ≤ _ := setIntegral_mono_set hf.integrableOn_Icc
      (ae_of_all _ fun _ => gaussianOverlap_nonneg hσ hR (Real.exp_pos _)) hsub.eventuallySubset

theorem truncatedKernel_tendsto {σ : ℝ} (hσ : 1 / 2 < σ) :
    Tendsto (truncatedKernel σ) atTop (𝓝 (∫ x, crossoverKernel (crossoverSlope σ) 1 x)) := by
  have hc : 0 < crossoverSlope σ := by unfold crossoverSlope; linarith [signalRadius_gt_two hσ]
  have ht := intervalIntegral_tendsto_integral
    (crossoverKernel_integrable hc zero_lt_one) tendsto_neg_atTop_atBot
    (show Tendsto (id : ℝ → ℝ) atTop atTop from tendsto_id)
  apply ht.congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with W hW
  simpa only [id_eq, truncatedKernel, integral_Icc_eq_integral_Ioc] using
    (intervalIntegral.integral_of_le (f := crossoverKernel (crossoverSlope σ) 1) (μ := volume)
      (show -W ≤ W by linarith))

theorem crossoverConstant_centered {σ : ℝ} (hσ : 1 / 2 < σ) :
    crossoverConstant σ = signalRadius σ ^ 2 * crossoverAmplitude σ 0 0 *
      (∫ x, crossoverKernel (crossoverSlope σ) 1 x) := by
  let f := crossoverKernel (crossoverSlope σ) (phi 0)
  let d := crossoverCenter σ 0 0
  let l := crossoverAmplitude σ 0 0
  have hl : 0 < l := Real.exp_pos _
  have hfun (w : ℝ) : f (d + w) = l * crossoverKernel (crossoverSlope σ) 1 w := by
    change overlapFactor (Real.exp (-crossoverSlope σ * (d + w))) (phi 0 * Real.exp (d + w)) = _
    have h₁ := crossoverIdeal_central σ 0 0 w
    have h₂ := crossoverIdeal_rare hσ 0 0 w
    simp only [zero_add, sub_zero] at h₂
    rw [h₁]
    change overlapFactor (l * Real.exp (-crossoverSlope σ * w)) (phi 0 * Real.exp (d + w)) = _
    have he : phi 0 * Real.exp (d + w) = l * Real.exp w := by
      rw [← Real.exp_log (phi_pos 0), ← Real.exp_add, ← add_assoc]
      exact h₂
    rw [he, overlap_homogeneous hl (Real.exp_pos _) (Real.exp_pos _)]
    simp [crossoverKernel]
  change signalRadius σ ^ 2 * (∫ x, f x) = _
  rw [← integral_add_left_eq_self (μ := volume) f d]
  simp_rw [hfun, integral_const_mul]
  ring

theorem exists_positive_truncation {σ : ℝ} (hσ : 1 / 2 < σ) :
    ∃ W > 0, 0 < truncatedKernel σ W := by
  have hK := crossoverConstant_pos hσ
  rw [crossoverConstant_centered hσ] at hK
  have hI : 0 < ∫ x, crossoverKernel (crossoverSlope σ) 1 x :=
    pos_of_mul_pos_right hK (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
  exact (((tendsto_order.mp (truncatedKernel_tendsto hσ)).1 0 hI).and
    (eventually_gt_atTop (0 : ℝ))).exists.imp fun _ h => ⟨h.2, h.1⟩

end Journal.Gaussian.Threshold
