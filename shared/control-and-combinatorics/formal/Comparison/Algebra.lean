import Comparison.Law
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

namespace Journal.Comparison

open Journal.Gaussian MeasureTheory Set
open scoped ENNReal InnerProductSpace

variable {d : ℕ}

def affineAction (a : ℝ) (m : SenderMark d) : Signal d := a • m.1

def shiftedAction (a : ℝ) (δ : SenderMark d → Signal d) (m : SenderMark d) : Signal d :=
  affineAction a m + δ m

@[fun_prop] theorem measurable_affineAction (a : ℝ) :
    Measurable (affineAction (d := d) a) := by
  unfold affineAction
  fun_prop

@[fun_prop] theorem measurable_shiftedAction (a : ℝ) {δ : SenderMark d → Signal d}
    (hδ : Measurable δ) : Measurable (shiftedAction a δ) := by
  unfold shiftedAction
  fun_prop

noncomputable def clippedShift (a h : ℝ) (m : SenderMark d) : Signal d :=
  if ‖m.2 - a • m.1‖ ≤ h then m.2 - a • m.1 else 0

@[fun_prop] theorem measurable_clippedShift (a h : ℝ) :
    Measurable (clippedShift (d := d) a h) := by
  unfold clippedShift
  exact Measurable.ite (measurableSet_le (by fun_prop) measurable_const)
    (by fun_prop) measurable_const

def retained (a h : ℝ) : Set (Transcript d) :=
  {s | ‖s.2.1 - a • s.1.1‖ ≤ h}

theorem measurableSet_retained (a h : ℝ) : MeasurableSet (retained (d := d) a h) :=
  measurableSet_le (by fun_prop) measurable_const

theorem shiftedAction_clipped_eq_mark (a h : ℝ) {s : Transcript d} (hs : s ∈ retained a h) :
    shiftedAction a (clippedShift a h) (senderMark s) = s.2.1 := by
  have hle : ‖s.2.1 - a • s.1.1‖ ≤ h := hs
  simp [shiftedAction, affineAction, clippedShift, senderMark, hle, add_comm (a • s.1.1)]

theorem law_clipped_restrict_retained (σ a h : ℝ) (p : NonSignalingPolicy d) :
    (law σ p (shiftedAction a (clippedShift a h))).restrict (retained a h) =
      (actualLaw σ p).restrict (retained a h) := by
  rw [← law_actual σ p, law, law, restrict_withDensity (measurableSet_retained a h),
    restrict_withDensity (measurableSet_retained a h)]
  apply withDensity_congr_ae
  change ∀ᵐ s ∂(staticLaw σ p).restrict (retained a h),
    noiseLikelihood (noise (shiftedAction a (clippedShift a h)) s) = noiseLikelihood (noise Prod.snd s)
  rw [ae_restrict_iff' (measurableSet_retained a h)]
  exact ae_of_all _ fun s hs => by
    unfold noise
    rw [shiftedAction_clipped_eq_mark a h hs]
    rfl

def receiverOffset (b : ℝ) (s : Transcript d) : Signal d := s.2.2 - b • s.1.2

def centeredOffset (b : ℝ) (δ : SenderMark d → Signal d) (s : Transcript d) : Signal d :=
  receiverOffset b s - (1 - b) • δ (senderMark s)

def zeroResidual (a b : ℝ) (s : Transcript d) : Signal d := a • s.1.1 - b • s.1.2

def noiseResidual (a b : ℝ) (δ : SenderMark d → Signal d) (s : Transcript d) : Signal d :=
  (1 - b) • (a • s.1.1) - b • noise (shiftedAction a δ) s

noncomputable def affineSampleCost (t a b : ℝ) (x n : Signal d) : ℝ :=
  t * ‖a • x - x‖ ^ 2 + ‖(1 - b) • (a • x) - b • n‖ ^ 2

noncomputable def sampleCost (t : ℝ) (c : SenderMark d → Signal d) (s : Transcript d) : ℝ :=
  t * ‖c (senderMark s) - s.1.1‖ ^ 2 + ‖c (senderMark s) - s.2.2‖ ^ 2

@[fun_prop] theorem measurable_receiverOffset (b : ℝ) :
    Measurable (receiverOffset (d := d) b) := by unfold receiverOffset; fun_prop

@[fun_prop] theorem measurable_centeredOffset (b : ℝ) {δ : SenderMark d → Signal d}
    (hδ : Measurable δ) : Measurable (centeredOffset b δ) := by unfold centeredOffset; fun_prop

@[fun_prop] theorem measurable_zeroResidual (a b : ℝ) :
    Measurable (zeroResidual (d := d) a b) := by unfold zeroResidual; fun_prop

@[fun_prop] theorem measurable_noiseResidual (a b : ℝ) {δ : SenderMark d → Signal d}
    (hδ : Measurable δ) : Measurable (noiseResidual a b δ) := by unfold noiseResidual; fun_prop

@[fun_prop] theorem measurable_sampleCost (t : ℝ) {c : SenderMark d → Signal d}
    (hc : Measurable c) : Measurable (sampleCost t c) := by unfold sampleCost; fun_prop

theorem noiseResidual_eq_zeroResidual_add (a b : ℝ) (δ : SenderMark d → Signal d)
    (s : Transcript d) :
    noiseResidual a b δ s = zeroResidual a b s + b • δ (senderMark s) := by
  simp only [noiseResidual, noise, shiftedAction, affineAction, zeroResidual,
    sub_smul, one_smul, smul_sub, smul_add, senderMark]
  abel

private theorem tracking_residual (a b : ℝ) (δ : SenderMark d → Signal d) (s : Transcript d) :
    shiftedAction a δ (senderMark s) - s.2.2 = noiseResidual a b δ s - centeredOffset b δ s := by
  rw [noiseResidual_eq_zeroResidual_add]
  simp only [centeredOffset, receiverOffset, zeroResidual, shiftedAction, affineAction,
    senderMark, sub_smul, one_smul]
  abel

/-- Pointwise expansion at the stationary affine slope. Only the one
noise–displacement cross term has to be removed by averaging. -/
theorem sampleCost_stationary (t a b : ℝ) (hstat : t * (a - 1) + (1 - b)^2 * a = 0)
    (δ : SenderMark d → Signal d) (s : Transcript d) :
    sampleCost t (shiftedAction a δ) s =
      affineSampleCost t a b s.1.1 (noise (shiftedAction a δ) s) +
      t * ‖δ (senderMark s)‖ ^ 2 + ‖centeredOffset b δ s‖ ^ 2 -
      2 * ⟪noiseResidual a b δ s, receiverOffset b s⟫_ℝ -
      (2 * (1 - b) * b) * ⟪noise (shiftedAction a δ) s, δ (senderMark s)⟫_ℝ := by
  unfold sampleCost affineSampleCost
  rw [tracking_residual a b δ s,
    norm_sub_sq_real (noiseResidual a b δ s) (centeredOffset b δ s)]
  have hsender : shiftedAction a δ (senderMark s) - s.1.1 =
      (a • s.1.1 - s.1.1) + δ (senderMark s) := by
    simp only [shiftedAction, affineAction, senderMark]
    abel
  rw [hsender, norm_add_sq_real]
  change _ = t * ‖a • s.1.1 - s.1.1‖ ^ 2 + ‖noiseResidual a b δ s‖ ^ 2 +
    t * ‖δ (senderMark s)‖ ^ 2 + ‖centeredOffset b δ s‖ ^ 2 - _ - _
  simp only [centeredOffset, inner_sub_right, real_inner_smul_right, inner_sub_left]
  have hn : ⟪noiseResidual a b δ s, δ (senderMark s)⟫_ℝ =
      (1 - b) * a * ⟪s.1.1, δ (senderMark s)⟫_ℝ -
        b * ⟪noise (shiftedAction a δ) s, δ (senderMark s)⟫_ℝ := by
    simp [noiseResidual, inner_sub_left, real_inner_smul_left, mul_assoc]
  rw [hn]
  simp only [real_inner_smul_left]
  have hc : (t * (a - 1) + (1 - b)^2 * a) * ⟪s.1.1, δ (senderMark s)⟫_ℝ = 0 := by
    rw [hstat, zero_mul]
  linear_combination 2 * hc

/-- Density of the zero-displacement law relative to the shifted law. -/
noncomputable def ratio (a : ℝ) (δ : SenderMark d → Signal d) (s : Transcript d) : ℝ :=
  Real.exp (-⟪noise (shiftedAction a δ) s, δ (senderMark s)⟫_ℝ -
    ‖δ (senderMark s)‖ ^ 2 / 2)

@[fun_prop] theorem measurable_ratio (a : ℝ) {δ : SenderMark d → Signal d} (hδ : Measurable δ) :
    Measurable (ratio a δ) := by unfold ratio; fun_prop

theorem noiseLikelihood_translate_ratio (n v : Signal d) :
    noiseLikelihood (n + v) =
      noiseLikelihood n * ENNReal.ofReal (Real.exp (-⟪n, v⟫_ℝ - ‖v‖ ^ 2 / 2)) := by
  unfold noiseLikelihood
  rw [← ENNReal.ofReal_mul (by positivity), norm_add_sq_real]
  congr 1
  rw [show -(‖n‖ ^ 2 + 2 * ⟪n, v⟫_ℝ + ‖v‖ ^ 2) / 2 =
      -(‖n‖ ^ 2) / 2 + (-⟪n, v⟫_ℝ - ‖v‖ ^ 2 / 2) by ring, Real.exp_add]
  ring

/-- Completing the Gaussian square for the second moment of the likelihood
ratio translates the noise by twice the displacement. -/
theorem noiseLikelihood_ratio_sq (n v : Signal d) :
    noiseLikelihood n * ENNReal.ofReal (Real.exp (-⟪n, v⟫_ℝ - ‖v‖ ^ 2 / 2) ^ 2) =
      ENNReal.ofReal (Real.exp (‖v‖ ^ 2)) * noiseLikelihood (n + (2 : ℝ) • v) := by
  rw [noiseLikelihood_translate_ratio, mul_left_comm,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ← Real.exp_natCast_mul]
  congr 3
  simp only [Nat.cast_ofNat, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  ring

theorem law_zero_eq_shifted_withDensity (σ a : ℝ) (p : NonSignalingPolicy d)
    {δ : SenderMark d → Signal d} (hδ : Measurable δ) :
    law σ p (affineAction a) =
      (law σ p (shiftedAction a δ)).withDensity (fun s => ENNReal.ofReal (ratio a δ s)) := by
  have hf : Measurable (fun s => noiseLikelihood (noise (shiftedAction a δ) s)) :=
    (noiseLikelihood_measurable d).comp (measurable_noise (measurable_shiftedAction a hδ))
  have hg : Measurable (fun s => ENNReal.ofReal (ratio a δ s)) :=
    ENNReal.measurable_ofReal.comp (measurable_ratio a hδ)
  rw [law, law, ← withDensity_mul _ hf hg]
  congr 1
  funext s
  have he : noise (affineAction a) s = noise (shiftedAction a δ) s + δ (senderMark s) := by
    simp only [noise, shiftedAction]
    abel
  rw [he, noiseLikelihood_translate_ratio]
  rfl

/-- The comparison cross term after subtracting the zero-displacement density. -/
noncomputable def correction (a b : ℝ) (δ : SenderMark d → Signal d) (s : Transcript d) :
    Signal d :=
  b • δ (senderMark s) + (1 - ratio a δ s) • zeroResidual a b s

theorem correction_eq_residual_sub (a b : ℝ) (δ : SenderMark d → Signal d) (s : Transcript d) :
    correction a b δ s = noiseResidual a b δ s - ratio a δ s • zeroResidual a b s := by
  rw [noiseResidual_eq_zeroResidual_add]
  simp only [correction, sub_smul, one_smul]
  abel

theorem correction_clipped_zero {a b h : ℝ} {s : Transcript d} (hs : s ∉ retained a h) :
    correction a b (clippedShift a h) s = 0 := by
  have hn : ¬‖s.2.1 - a • s.1.1‖ ≤ h := hs
  simp [correction, ratio, senderMark, clippedShift, hn]

/-- Young's inequality in the form used to absorb the likelihood correction. -/
theorem young_inner {ε : ℝ} (hε : 0 < ε) (s g : Signal d) :
    2 * ⟪s, g⟫_ℝ ≤ ε * ‖s‖ ^ 2 + ε⁻¹ * ‖g‖ ^ 2 := by
  have hs := mul_nonneg (inv_nonneg.mpr hε.le) (sq_nonneg (ε * ‖s‖ - ‖g‖))
  have he : ε⁻¹ * (ε * ‖s‖ - ‖g‖) ^ 2 =
      ε * ‖s‖ ^ 2 + ε⁻¹ * ‖g‖ ^ 2 - 2 * (‖s‖ * ‖g‖) := by
    field_simp [hε.ne']
    ring
  rw [he, sub_nonneg] at hs
  exact (mul_le_mul_of_nonneg_left (real_inner_le_norm s g) (by norm_num)).trans hs

theorem young_absorb_pointwise {t ε R : ℝ} (hε : 0 < ε)
    (δ s g : Signal d) (hg : ‖g‖ ^ 2 ≤ (t * ε / 2) * ‖δ‖ ^ 2 + ε * R) :
    (t / 2) * ‖δ‖ ^ 2 + (1 - ε) * ‖s‖ ^ 2 - R ≤
      t * ‖δ‖ ^ 2 + ‖s‖ ^ 2 - 2 * ⟪s, g⟫_ℝ := by
  have hi := mul_le_mul_of_nonneg_left hg (inv_nonneg.mpr hε.le)
  have heq : ε⁻¹ * (t * ε / 2 * ‖δ‖ ^ 2 + ε * R) =
      (t / 2) * ‖δ‖ ^ 2 + R := by
    field_simp [hε.ne']
  rw [heq] at hi
  linarith only [young_inner hε s g, hi]

#print axioms sampleCost_stationary
#print axioms law_zero_eq_shifted_withDensity
#print axioms noiseLikelihood_ratio_sq
#print axioms young_absorb_pointwise

end Journal.Comparison
