import WindowProjection.Overlap

namespace Journal.WindowProjection

open Journal.Gaussian Journal.Gaussian.Threshold Journal.Window
open MeasureTheory
open scoped ENNReal

noncomputable section

variable {d : ℕ}

/-- Exact conversion to the manuscript's normalized scalar crossover window. -/
theorem modeOverlapOn_eq_windowOverlap {e : Signal d} (he : ‖e‖ = 1)
    {σ ε R m z : ℝ} (hε : 0 ≤ ε) (hR : 0 < R) (hm : 0 ≤ m) (r : ℝ) :
    modeOverlapOn (m * sourceMass σ R) (height σ R z • e)
        (crossoverWindow e (observationLevel σ R) (ε * R) r) =
      perpendicularMass e r *
        ENNReal.ofReal ((tariff R * sourceMass σ R / R ^ 2) * windowOverlap σ ε R m z) := by
  have hP : 0 < sourceMass σ R := div_pos (phi_pos _) hR
  have hmass := mul_nonneg hm hP.le
  rw [modeOverlapOn_eq_scalarOverlapOn he hmass, scalarOverlapOn_eq_ofReal_integral hmass]
  change perpendicularMass e r * ENNReal.ofReal
    (∫ y in Set.Icc (observationLevel σ R - ε * R) (observationLevel σ R + ε * R),
      physicalOverlap σ R m z y) = _
  have ht : 0 < tariff R := Real.exp_pos _
  have heq : (∫ y in Set.Icc (observationLevel σ R - ε * R) (observationLevel σ R + ε * R),
      physicalOverlap σ R m z y) =
      (tariff R * sourceMass σ R / R ^ 2) * windowOverlap σ ε R m z := by
    rw [windowOverlap_physical hε hR hm]
    field_simp [hR.ne', hP.ne', ht.ne']
  rw [heq]

/-- The same formula at the physical observation scale, with tariff t. -/
theorem modeOverlapOn_eq_windowOverlap_at_scale {e : Signal d} (he : ‖e‖ = 1)
    {σ ε t m z : ℝ} (hε : 0 ≤ ε) (ht : 0 < t) (ht1 : t < 1) (hm : 0 ≤ m) (r : ℝ) :
    let R := observationScale t
    modeOverlapOn (m * rareMassScale σ t) (height σ R z • e)
        (crossoverWindow e (observationLevel σ R) (ε * R) r) =
      perpendicularMass e r *
        ENNReal.ofReal ((t * rareMassScale σ t / R ^ 2) * windowOverlap σ ε R m z) := by
  have hR : 0 < observationScale t := Real.sqrt_pos.mpr (mul_pos (by norm_num)
    (Real.log_pos ((lt_div_iff₀ ht).mpr (by simpa using ht1))))
  simpa only [sourceMass_eq, tariff_observationScale ht ht1.le] using
    (modeOverlapOn_eq_windowOverlap (σ := σ) (z := z) he hε hR hm r)

/-- The actual pair of window costs bounds the scalar comparison term,
including its physical normalization and the transverse probability. -/
theorem window_loss_ge_scalar_at_scale (σ : ℝ) (p : DeterministicPolicy d)
    {e : Signal d} (he : ‖e‖ = 1) {S : Set (Signal d)} (hS : MeasurableSet S)
    {t ε m z δ r : ℝ} (ht : 0 < t) (ht1 : t < 1) (hε : 0 ≤ ε) (hm : 0 ≤ m)
    (hδ : 0 ≤ δ) (hr : 0 ≤ r) (hH : δ ≤ height σ (observationScale t) z)
    (hmass : (sourceLaw d σ).real S = m * rareMassScale σ t)
    (hmode : ∀ x ∈ S, ‖p.sender x - height σ (observationScale t) z • e‖ ≤ δ) :
    let R := observationScale t
    let H := height σ R z
    let Y := observationLevel σ R
    let L := |Y - H| + ε * R + r
    let W := crossoverWindow e Y (ε * R) r
    perpendicularMass e r *
      ENNReal.ofReal ((t * rareMassScale σ t) *
        (likelihoodFactor L δ * ((H - δ) / R) ^ 2 * windowOverlap σ ε R m z)) ≤
      centralTrackingOn p W + rareTrackingOn σ p S W := by
  let R := observationScale t
  let H := height σ R z
  let Y := observationLevel σ R
  let L := |Y - H| + ε * R + r
  let W := crossoverWindow e Y (ε * R) r
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  have hw := window_loss_lower_crossover σ p hS he hδ hH Y (mul_nonneg hε hR) hr hmode
  change ENNReal.ofReal (likelihoodFactor L δ * (H - δ) ^ 2) *
    modeOverlapOn ((sourceLaw d σ).real S) (H • e) W ≤ _ at hw
  have hmodes := modeOverlapOn_eq_windowOverlap_at_scale (σ := σ) (z := z) he hε ht ht1 hm r
  change modeOverlapOn (m * rareMassScale σ t) (H • e) W =
    perpendicularMass e r * ENNReal.ofReal
      ((t * rareMassScale σ t / R ^ 2) * windowOverlap σ ε R m z) at hmodes
  rw [hmass, hmodes] at hw
  change perpendicularMass e r * ENNReal.ofReal ((t * rareMassScale σ t) *
      (likelihoodFactor L δ * ((H - δ) / R) ^ 2 * windowOverlap σ ε R m z)) ≤ _
  refine le_trans (le_of_eq ?_) hw
  rw [mul_left_comm (ENNReal.ofReal (likelihoodFactor L δ * (H - δ) ^ 2)),
    ← ENNReal.ofReal_mul (mul_nonneg (likelihoodFactor_pos L δ).le (sq_nonneg _))]
  congr 2
  rw [div_pow]
  ring

#print axioms modeOverlapOn_eq_windowOverlap
#print axioms window_loss_ge_scalar_at_scale

end
end Journal.WindowProjection
