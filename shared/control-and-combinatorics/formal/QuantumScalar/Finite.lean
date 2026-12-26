import QuantumScalar.Activation
import Threshold.ScalarComparison

namespace Journal.QuantumScalar

open Journal.Gaussian Journal.Gaussian.Threshold
open MeasureTheory ProbabilityTheory Filter Set

noncomputable section

def virtualEffort (σ R z : ℝ) (f : ℝ → ℝ) : ℝ :=
  height σ R z / R * ∫ s, (2 * σ * s - z) * f s

/-- The normalized scalar effort is the original first potential of the
virtual sender that activates at the chosen centre. -/
theorem virtualEffort_eq_gaussian (σ : ℝ) {R : ℝ} (hR : 0 < R) (z : ℝ)
    (a : ℝ → ℝ) :
    (∫ x, a (R * (x - sourceLevel σ R)) *
      (2 * σ * x * height σ R z - height σ R z ^ 2) ∂gaussianReal 0 1) =
      sourceMass σ R * virtualEffort σ R z (activeDensity σ R a) := by
  let H := height σ R z
  let G := fun s => (2 * σ * s - z) * a s
  have hpoint (x : ℝ) : a (R * (x - sourceLevel σ R)) * (2 * σ * x * H - H ^ 2) =
      H / R * G (R * (x - sourceLevel σ R)) := by
    have h : 2 * σ * x * H - H ^ 2 = H / R * (2 * σ * (R * (x - sourceLevel σ R)) - z) := by
      unfold H height
      field_simp [hR.ne']
      ring
    rw [h]
    unfold G
    ring
  change (∫ x, a (R * (x - sourceLevel σ R)) * (2 * σ * x * H - H ^ 2) ∂gaussianReal 0 1) = _
  simp_rw [hpoint]
  have hG : (fun s => G s * sourceDensity σ R s) =
      fun s => (2 * σ * s - z) * activeDensity σ R a s := by
    funext s
    unfold G activeDensity
    ring
  rw [integral_const_mul, gaussian_source_change σ hR G, hG]
  unfold virtualEffort
  change H / R * (sourceMass σ R * _) = sourceMass σ R * (H / R * _)
  ring

theorem virtualEffort_le_finiteEffort {σ R m z : ℝ} (hσ : 0 ≤ σ) (hR : 0 < R)
    (hb : 0 < sourceLevel σ R / R) (hm : 0 ≤ m) (hH : 0 ≤ height σ R z)
    {f : ℝ → ℝ} (hf : DensityBound σ R f) (hmass : ∫ s, f s = m) :
    virtualEffort σ R z f ≤ finiteEffort σ R m z := by
  rcases hm.eq_or_lt with hzero | hpos
  · have hmass0 : ∫ s, f s = 0 := hmass.trans hzero.symm
    have hf0 := (integral_eq_zero_iff_of_nonneg_ae
      (hf.bounded.mono fun _ hs => hs.1) (hf.integrable hR)).mp hmass0
    have hz : (∫ s, (2 * σ * s - z) * f s) = 0 := by
      calc
        _ = ∫ _s : ℝ, (0 : ℝ) := by
          apply integral_congr_ae
          filter_upwards [hf0] with s hs
          simp [show f s = 0 from hs]
        _ = 0 := integral_zero _ _
    simp [virtualEffort, hz, finiteEffort, ← hzero]
  · exact gaussianSource_effort_le hσ hR hb hpos hH f (hf.integrable hR)
      (hf.first_integrable hR) hmass hf.bounded

def observationWindow (σ ε R : ℝ) : Set ℝ :=
  Icc (observationLevel σ R - ε * R) (observationLevel σ R + ε * R)

def centralRisk (σ ε R : ℝ) (v : ℝ → ℝ) : ℝ :=
  ∫ y in observationWindow σ ε R, phi y * v y ^ 2

def rareRisk (σ ε R m z h : ℝ) (v : ℝ → ℝ) : ℝ :=
  ∫ y in observationWindow σ ε R,
    (m * sourceMass σ R * phi (y - height σ R z)) * (h - v y) ^ 2

def clipReceiver (h : ℝ) (v : ℝ → ℝ) (y : ℝ) : ℝ := min h (max 0 (v y))

theorem clipReceiver_valid {h : ℝ} (hh : 0 ≤ h) {v : ℝ → ℝ} (hv : Measurable v) :
    Measurable (clipReceiver h v) ∧ ∀ y, clipReceiver h v y ∈ Icc 0 h :=
  ⟨measurable_const.min (measurable_const.max hv), fun _ =>
    ⟨le_min hh (le_max_left _ _), min_le_left _ _⟩⟩

theorem clipReceiver_sq_le {h : ℝ} (hh : 0 ≤ h) (v : ℝ → ℝ) (y : ℝ) :
    clipReceiver h v y ^ 2 ≤ v y ^ 2 ∧ (h - clipReceiver h v y) ^ 2 ≤ (h - v y) ^ 2 := by
  by_cases hv : v y ≤ 0
  · rw [clipReceiver, max_eq_left hv, min_eq_right hh]
    constructor <;> nlinarith only [hh, hv, sq_nonneg (v y), mul_nonpos_of_nonneg_of_nonpos hh hv]
  · have hp : 0 ≤ v y := (lt_of_not_ge hv).le
    rw [clipReceiver, max_eq_right hp]
    by_cases hvh : v y ≤ h
    · rw [min_eq_right hvh]
      exact ⟨le_rfl, le_rfl⟩
    · rw [min_eq_left (lt_of_not_ge hvh).le]
      simpa only [sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0)] using
        And.intro (pow_le_pow_left₀ hh (lt_of_not_ge hvh).le 2) (sq_nonneg (h - v y))

private theorem scaledRisk_integrable {σ ε R m z h : ℝ}
    (hR : 0 < R) (hm : 0 ≤ m) (_hh : 0 ≤ h) {v : ℝ → ℝ} (hv : Measurable v)
    (hclip : ∀ y ∈ observationWindow σ ε R, v y ∈ Icc 0 h) :
    IntegrableOn (fun y => phi y * v y ^ 2) (observationWindow σ ε R) ∧
      IntegrableOn (fun y => (m * sourceMass σ R * phi (y - height σ R z)) * (h - v y) ^ 2)
        (observationWindow σ ε R) := by
  have hφ : Continuous phi := by
    rw [show phi = fun s => phi 0 * Real.exp (-s ^ 2 / 2) from funext phi_eq]
    fun_prop
  let P := m * sourceMass σ R
  have hP : 0 ≤ P := mul_nonneg hm (div_pos (phi_pos _) hR).le
  have hW : MeasurableSet (observationWindow σ ε R) := measurableSet_Icc
  have hcen : IntegrableOn (fun y => phi y * h ^ 2) (observationWindow σ ε R) :=
    (hφ.mul continuous_const).integrableOn_Icc
  have hrare : IntegrableOn (fun y => P * phi (y - height σ R z) * h ^ 2) (observationWindow σ ε R) :=
    ((continuous_const.mul (hφ.comp (continuous_id.sub continuous_const))).mul continuous_const).integrableOn_Icc
  constructor
  · apply hcen.mono' (hφ.measurable.mul (hv.pow_const 2)).aestronglyMeasurable
    filter_upwards [ae_restrict_mem hW] with y hy
    obtain ⟨h₁, h₂⟩ := hclip y hy
    change ‖phi y * v y ^ 2‖ ≤ phi y * h ^ 2
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (phi_pos y).le (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₁ h₂ 2) (phi_pos y).le
  · have hmeas : Measurable (fun y => P * phi (y - height σ R z) * (h - v y) ^ 2) := by
      have := hφ.measurable
      fun_prop
    apply hrare.mono' hmeas.aestronglyMeasurable
    filter_upwards [ae_restrict_mem hW] with y hy
    obtain ⟨h₁, h₂⟩ := hclip y hy
    have hp := mul_nonneg hP (phi_pos (y - height σ R z)).le
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hp (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sub_nonneg.mpr h₂) (sub_le_self _ h₁) 2) hp

/-- Scalar comparison at finite scale, with any common nonnegative penalty
coefficient and physical upper/lower bounds on the three input costs. -/
theorem controlledGain_le_finiteGain {σ ε t m z h β E C A : ℝ}
    (hσ : 1 / 2 < σ) (hε : 0 ≤ ε) (ht : 0 < t) (ht1 : t < 1)
    (hm : 0 ≤ m) (hh : 0 ≤ h) (hβ : 0 ≤ β)
    (hb : 0 < sourceLevel σ (observationScale t) / observationScale t)
    (hH : 0 ≤ height σ (observationScale t) z)
    {f v : ℝ → ℝ} (hf : DensityBound σ (observationScale t) f) (hmass : ∫ s, f s = m)
    (hv : Measurable v) (hclip : ∀ y ∈ observationWindow σ ε (observationScale t), v y ∈ Icc 0 h)
    (hE : E ≤ (t * rareMassScale σ t) * virtualEffort σ (observationScale t) z f)
    (hC : β * centralRisk σ ε (observationScale t) v ≤ C)
    (hA : β * rareRisk σ ε (observationScale t) m z h v ≤ A) :
    let R := observationScale t
    E - C - A ≤ (t * rareMassScale σ t) * finiteGain σ ε R m z (effectivePenaltyWeight σ R β h) := by
  let R := observationScale t
  let Q := t * rareMassScale σ t
  let w := effectivePenaltyWeight σ R β h
  let O := windowOverlap σ ε R m z
  have hR : 0 < R := Real.sqrt_pos.mpr (mul_pos (by norm_num)
    (Real.log_pos ((lt_div_iff₀ ht).mpr (by simpa using ht1))))
  have hQ : 0 < Q := mul_pos ht (div_pos (phi_pos _) hR)
  have ha : signalRadius σ ≠ 0 := by linarith [signalRadius_gt_two hσ]
  have he := virtualEffort_le_finiteEffort (by linarith : 0 ≤ σ) hR hb hm hH hf hmass
  have he' : E ≤ Q * finiteEffort σ R m z :=
    hE.trans (mul_le_mul_of_nonneg_left he hQ.le)
  obtain ⟨hci, hai⟩ := scaledRisk_integrable hR hm hh hv hclip
  have hLoss := physical_window_loss_lower (σ := σ) (ε := ε) (R := R) (m := m) (z := z)
    hε hR hm v h (hci.add hai)
  have hLoss' : (h / R) ^ 2 * O ≤ (centralRisk σ ε R v + rareRisk σ ε R m z h v) /
      (tariff R * sourceMass σ R) :=
    hLoss.trans_eq (congrArg (fun a : ℝ => a / (tariff R * sourceMass σ R)) (integral_add hci hai))
  rw [tariff_observationScale ht ht1.le, sourceMass_eq] at hLoss'
  have hpen : Q * (w * signalRadius σ ^ 2 * O) ≤ C + A := by
    calc
      _ = β * (((h / R) ^ 2 * O) * Q) := by
        unfold w effectivePenaltyWeight
        rw [div_mul_cancel₀ _ (pow_ne_zero 2 ha)]
        ring
      _ ≤ β * (centralRisk σ ε R v + rareRisk σ ε R m z h v) :=
        mul_le_mul_of_nonneg_left ((le_div_iff₀ hQ).mp hLoss') hβ
      _ = β * centralRisk σ ε R v + β * rareRisk σ ε R m z h v := by ring
      _ ≤ _ := add_le_add hC hA
  change E - C - A ≤ Q * finiteGain σ ε R m z w
  unfold finiteGain
  rw [mul_sub]
  linarith only [he', hpen]

#print axioms virtualEffort_eq_gaussian
#print axioms controlledGain_le_finiteGain

end
end Journal.QuantumScalar
