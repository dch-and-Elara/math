import Localization.Asymptotic
import Coarse.Source
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace Journal.SourceUpper

open Gaussian MeasureTheory Filter Set
open scoped ENNReal Topology

variable {d : ℕ}

/-- Tail of the unscaled physical source at the logarithmic observation scale. -/
def sourceTail (d : ℕ) (M t : ℝ) : Set (Signal d) :=
  {x | M * observationScale t ≤ ‖x‖}

theorem sourceTail_measurable (d : ℕ) (M t : ℝ) : MeasurableSet (sourceTail d M t) :=
  measurableSet_le measurable_const (by fun_prop)

private theorem wider_scale {σ M ξ : ℝ} (hσ : 0 < σ) (hM : 0 < M) (hξ : ξ < M ^ 2 / σ ^ 2) :
    ∃ τ : ℝ, σ ≤ τ ∧ ξ < M ^ 2 * ((σ⁻¹) ^ 2 - (τ⁻¹) ^ 2) := by
  let G := M ^ 2 / σ ^ 2 - ξ
  have hG : 0 < G := sub_pos.mpr hξ
  have hs : 0 < Real.sqrt G := Real.sqrt_pos.mpr hG
  let τ := σ + M / Real.sqrt G
  have hστ : σ ≤ τ := le_add_of_nonneg_right (div_nonneg hM.le hs.le)
  have hτ : 0 < τ := hσ.trans_le hστ
  have hsmall : M / τ < Real.sqrt G := by
    have h : M / Real.sqrt G < τ := by dsimp [τ]; linarith
    exact (div_lt_iff₀ hτ).mpr (by simpa only [mul_comm τ] using (div_lt_iff₀ hs).mp h)
  have hsq : (M / τ) ^ 2 < G := by
    rw [← Real.sq_sqrt hG.le]
    exact (sq_lt_sq₀ (div_nonneg hM.le hτ.le) hs.le).mpr hsmall
  refine ⟨τ, hστ, ?_⟩
  rw [show M ^ 2 * ((σ⁻¹) ^ 2 - (τ⁻¹) ^ 2) = M ^ 2 / σ ^ 2 - (M / τ) ^ 2 by
    field_simp [hσ.ne', hτ.ne']]
  exact (lt_sub_comm).mp hsq

private theorem polynomial_exp_tendsto (a b : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun R : ℝ => (a * R ^ 2 + b) * Real.exp (-δ * R ^ 2)) atTop (𝓝 0) := by
  have hR : Tendsto (fun R : ℝ => R ^ 2) atTop atTop := tendsto_pow_atTop (by decide : 2 ≠ 0)
  have hp := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 δ hδ).comp hR
  have hc := Real.tendsto_exp_neg_atTop_nhds_zero.comp (hR.const_mul_atTop hδ)
  have h := (hp.const_mul a).add (hc.const_mul b)
  simp only [Function.comp_def, Real.rpow_one, neg_mul, mul_zero, add_zero] at h
  apply h.congr
  intro R
  ring

/-- For any exponent strictly below the Gaussian rate, both the source
probability and the unnormalized source second moment are eventually at
most the corresponding power of the effort weight. -/
theorem eventually_sourceTail_le (d : ℕ) {σ M ξ : ℝ} (hσ : 0 < σ) (hM : 0 < M)
    (hξ₀ : 0 < ξ) (hξ : ξ < M ^ 2 / σ ^ 2) :
    ∀ᶠ t in cheapLimit,
      sourceLaw d σ (sourceTail d M t) ≤ ENNReal.ofReal (t ^ ξ) ∧
      (∫ x in sourceTail d M t, ‖x‖ ^ 2 ∂sourceLaw d σ) ≤ t ^ ξ := by
  obtain ⟨τ, hστ, hmargin⟩ := wider_scale hσ hM hξ
  let b := M ^ 2 * ((σ⁻¹) ^ 2 - (τ⁻¹) ^ 2)
  let K := (τ / σ) ^ d
  have hb : 0 < b := hξ₀.trans hmargin
  have hK : 0 ≤ K := pow_nonneg (div_nonneg (hσ.trans_le hστ).le hσ.le) _
  obtain ⟨B, hB, C, hC, hmoment⟩ := source_square_event d σ (D := b / 2) (by positivity)
  have hδ : 0 < (b - ξ) / 2 := by linarith
  have hlim := (polynomial_exp_tendsto (B * K) (K + C) hδ).comp
    Localization.observationScale_tendsto_atTop
  have hp : ∀ᶠ t in cheapLimit, 0 < t ∧ t < 1 :=
    eventually_cheapLimit_iff.mpr ⟨1, zero_lt_one, fun _ ht ht1 => ⟨ht, ht1⟩⟩
  filter_upwards [hp, hlim.eventually (Iio_mem_nhds zero_lt_one)] with t ht hsmall
  let R := observationScale t
  let S := sourceTail d M t
  have hscale := Localization.observationScale_parameters ht.1 ht.2
  have hmass : sourceLaw d σ S ≤ ENNReal.ofReal (K * t ^ b) :=
    Localization.source_box_mass_le σ τ M R t hσ hστ hM.le hscale.1 ht.1 hscale.2
      (sourceTail_measurable d M t) (fun _ hx => hx)
  have hmass' : (sourceLaw d σ).real S ≤ K * t ^ b := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmass
    rwa [ENNReal.toReal_ofReal (mul_nonneg hK (Real.rpow_nonneg ht.1.le _))] at h
  have hexp (e : ℝ) : Real.exp (-(e / 2) * R ^ 2) = t ^ e := by
    rw [Real.rpow_def_of_pos ht.1, show R ^ 2 = -2 * Real.log t from hscale.2]
    congr 1
    ring
  let L := B * K * R ^ 2 + (K + C)
  have hnorm : L * t ^ (b - ξ) ≤ 1 := by
    change L * Real.exp (-((b - ξ) / 2) * R ^ 2) < 1 at hsmall
    rw [hexp] at hsmall
    exact hsmall.le
  have hdom : L * t ^ b ≤ t ^ ξ := by
    have h := mul_le_mul_of_nonneg_right hnorm (Real.rpow_nonneg ht.1.le ξ)
    rwa [mul_assoc, ← Real.rpow_add ht.1, sub_add_cancel, one_mul] at h
  have hpow : 0 ≤ t ^ b := Real.rpow_nonneg ht.1.le _
  have hBR : 0 ≤ B * R ^ 2 := mul_nonneg hB.le (sq_nonneg _)
  have hKL : K ≤ L := by
    dsimp [L]
    nlinarith only [hC, mul_nonneg hBR hK]
  refine ⟨hmass.trans (ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right hKL hpow).trans hdom)), ?_⟩
  calc
    _ ≤ B * R ^ 2 * (sourceLaw d σ).real S + C * Real.exp (-(b / 2) * R ^ 2) := hmoment R S
    _ ≤ B * R ^ 2 * (K * t ^ b) + C * t ^ b := by
      rw [hexp]
      exact add_le_add (mul_le_mul_of_nonneg_left hmass' hBR) le_rfl
    _ ≤ L * t ^ b := by
      change _ ≤ (B * K * R ^ 2 + (K + C)) * t ^ b
      nlinarith only [mul_nonneg hK hpow]
    _ ≤ t ^ ξ := hdom

/-- The same tail read from the source coordinate of a physical transcript. -/
def transcriptTail (d : ℕ) (M t : ℝ) : Set (Transcript d) :=
  {s | M * observationScale t ≤ ‖s.1.1‖}

theorem transcriptTail_measurable (d : ℕ) (M t : ℝ) :
    MeasurableSet (transcriptTail d M t) :=
  (sourceTail_measurable d M t).preimage (by fun_prop)

/-- The physical source marginal gives both equalities on the full tail. -/
theorem actual_tail_eq (σ M t : ℝ) (p : NonSignalingPolicy d) :
    actualLaw σ p (transcriptTail d M t) = sourceLaw d σ (sourceTail d M t) ∧
      (∫ s in transcriptTail d M t, ‖s.1.1‖ ^ 2 ∂actualLaw σ p) =
        ∫ x in sourceTail d M t, ‖x‖ ^ 2 ∂sourceLaw d σ := by
  let f : Transcript d → Signal d := fun s => s.1.1
  have hf : Measurable f := by unfold f; fun_prop
  have hs := sourceTail_measurable d M t
  have hmap : (actualLaw σ p).map f = sourceLaw d σ := Coarse.actual_map_source σ p
  constructor
  · rw [← hmap, Measure.map_apply hf hs]
    rfl
  · rw [← hmap, setIntegral_map hs (by fun_prop) hf.aemeasurable]
    rfl

/-- One eventual bound holds for all policies and all subsets of the tail.
The restriction of the physical law allows an arbitrary subset. -/
theorem eventually_actual_tail_subset_le (d : ℕ) {σ M ξ : ℝ}
    (hσ : 0 < σ) (hM : 0 < M) (hξ₀ : 0 < ξ) (hξ : ξ < M ^ 2 / σ ^ 2) :
    ∀ᶠ t in cheapLimit, ∀ (p : NonSignalingPolicy d) (A : Set (Transcript d)),
      A ⊆ transcriptTail d M t →
      actualLaw σ p A ≤ ENNReal.ofReal (t ^ ξ) ∧
        (∫ s in A, ‖s.1.1‖ ^ 2 ∂actualLaw σ p) ≤ t ^ ξ := by
  filter_upwards [eventually_sourceTail_le d hσ hM hξ₀ hξ] with t ht p A hA
  have he := actual_tail_eq σ M t p
  refine ⟨(measure_mono hA).trans (he.1.trans_le ht.1), ?_⟩
  have hi := ((Coarse.actual_memLp_source σ p).integrable_norm_pow (by decide : 2 ≠ 0)).restrict
    (s := transcriptTail d M t)
  exact (setIntegral_mono_set hi (ae_of_all _ fun _ => sq_nonneg _)
    (Eventually.of_forall fun _ hx => hA hx)).trans (he.2.trans_le ht.2)

/-- The actual tail bounds in real probability notation. -/
theorem eventually_actual_tail_subset_real_le (d : ℕ) {σ M ξ : ℝ}
    (hσ : 0 < σ) (hM : 0 < M) (hξ₀ : 0 < ξ) (hξ : ξ < M ^ 2 / σ ^ 2) :
    ∀ᶠ t in cheapLimit, ∀ (p : NonSignalingPolicy d) (A : Set (Transcript d)),
      A ⊆ transcriptTail d M t →
      (actualLaw σ p).real A ≤ t ^ ξ ∧
        (∫ s in A, ‖s.1.1‖ ^ 2 ∂actualLaw σ p) ≤ t ^ ξ := by
  have hp : ∀ᶠ t in cheapLimit, 0 < t :=
    eventually_cheapLimit_iff.mpr ⟨1, zero_lt_one, fun _ ht _ => ht⟩
  filter_upwards [hp, eventually_actual_tail_subset_le d hσ hM hξ₀ hξ] with t ht he p A hA
  obtain ⟨hprob, hmoment⟩ := he p A hA
  refine ⟨?_, hmoment⟩
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hprob
  rwa [ENNReal.toReal_ofReal (Real.rpow_nonneg ht.le _)] at h

end Journal.SourceUpper
