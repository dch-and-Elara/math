import Profitable.Geometry
import Gaussian.PhysicalMass

namespace Journal.Profitable

open Gaussian Gaussian.Threshold Coarse SourceUpper MeasureTheory Filter Set
open scoped Topology

private theorem eventually_power_small (σ : ℝ) {ξ δ : ℝ}
    (hξ : rareSlope σ ^ 2 < ξ) (hδ : 0 < δ) :
    ∀ᶠ t in cheapLimit, t ^ ξ ≤ δ * rareMassScale σ t := by
  let α := rareSlope σ ^ 2
  let κ := (ξ - α) / 2
  have hκ : 0 < κ := half_pos (sub_pos.mpr hξ)
  have hlim := Journal.RateBridge.rpow_mul_observationScale_pow_tendsto hκ 0
  simp only [pow_zero, mul_one] at hlim
  have ht : ∀ᶠ t in cheapLimit, 0 < t :=
    eventually_cheapLimit_iff.mpr ⟨1, zero_lt_one, fun _ hp _ => hp⟩
  filter_upwards [ht, Journal.RateBridge.rareMassScale_eventually_rpow_bounds σ hκ,
    hlim.eventually (Iio_mem_nhds hδ)] with t ht hP hs
  have hs' : t ^ κ ≤ δ := le_of_lt hs
  calc
    t ^ ξ = t ^ κ * t ^ (α + κ) := by
      rw [← Real.rpow_add ht, show κ + (α + κ) = ξ by dsimp [κ]; ring]
    _ ≤ δ * rareMassScale σ t :=
      mul_le_mul hs' hP.1 (Real.rpow_nonneg ht.le _) hδ.le

/-- The source second moment discarded by the geometric cuts is `o(P)`,
uniformly over all strategies with the fixed positive near-gain margin. -/
theorem eventually_exceptional_source_square_le (d : ℕ) {σ γ η ε δ : ℝ}
    (hσ : 1 / 2 < σ) (hγ : 0 < γ) (hη : 0 < η) (hε : 0 < ε) (hε₁ : ε < 1 / 8)
    (hδ : 0 < δ) :
    ∀ᶠ t in cheapLimit, ∀ p : NonSignalingPolicy d, NearGain σ γ t p →
      (∫ s in exceptionalEvent d σ η ε t, ‖s.1.1‖ ^ 2 ∂actualLaw σ p) ≤ δ * rareMassScale σ t := by
  let M := signalRadius σ / 2 + ε
  have hσ₀ : 0 < σ := by linarith
  have hA : 0 < signalRadius σ / 2 := by linarith [signalRadius_gt_two hσ]
  have hM : 0 < M := add_pos hA hε
  have hgap : rareSlope σ ^ 2 < M ^ 2 / σ ^ 2 := by
    rw [← GainExponent.crossing_source_exponent hσ]
    exact div_lt_div_of_pos_right ((sq_lt_sq₀ hA.le hM.le).mpr (lt_add_of_pos_right _ hε))
      (sq_pos_of_pos hσ₀)
  obtain ⟨ξ, hξ, hξM⟩ := exists_between hgap
  have hξ₀ : 0 < ξ := (sq_nonneg _).trans_lt hξ
  obtain ⟨v, hv, hexclude⟩ := compact_exclusion hσ hγ (badPairs_compact d σ η ε)
    (fun _ hm => badPairs_strict hσ hη hε hε₁ hm)
  have hAff := (affineSlope_zero_limit σ).abs.mul_const M
  rw [abs_zero, zero_mul] at hAff
  have houter := eventually_actual_tail_subset_le d hσ₀ hM hξ₀ hξM
  have hsmall := eventually_power_small σ hξ (show 0 < δ / 2 by positivity)
  have habsorb := near_power_error d hσ hγ hv 2
    (show 0 < δ / (2 * M ^ 2) by positivity)
  filter_upwards [observationScale_tendsto.eventually (eventually_gt_atTop (0 : ℝ)),
    hAff.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 / 8 by norm_num)), hexclude, houter, hsmall, habsorb]
    with t hR ha hbad htail htail' hne p hp
  let E := exceptionalEvent d σ η ε t
  let T := transcriptTail d M t
  let μ := actualLaw σ p
  let R := observationScale t
  let q := discardedProbability σ t p
  let P := rareMassScale σ t
  have ha' : |affineSlope σ t| * M ≤ 1 / 8 := le_of_lt ha
  have hsub : E \ T ⊆ rarePairEvent σ t (badPairs d σ η ε) := by
    intro s hs
    exact (exceptionalEvent_subset_tail_union hR ha' hs.1).resolve_left hs.2
  have heM : MeasurableSet E := exceptionalEvent_measurable d σ η ε t
  have htM : MeasurableSet T := transcriptTail_measurable d M t
  have hhi : (∫ s in E ∩ T, ‖s.1.1‖ ^ 2 ∂μ) ≤ (δ / 2) * P :=
    ((htail p (E ∩ T) inter_subset_right).2).trans htail'
  have hmass : μ.real (E \ T) ≤ q * t ^ v :=
    (measureReal_mono hsub (measure_ne_top _ _)).trans (hbad p hp)
  have hi : Integrable (fun s : Transcript d => ‖s.1.1‖ ^ 2) μ :=
    (actual_memLp_source σ p).integrable_norm_pow (by decide)
  have hlo : (∫ s in E \ T, ‖s.1.1‖ ^ 2 ∂μ) ≤ (δ / 2) * P := by
    calc
      _ ≤ ∫ _ in E \ T, (M * R) ^ 2 ∂μ := by
        apply setIntegral_mono_on hi.restrict (integrable_const _) (heM.diff htM)
        intro s hs
        have hn : ‖s.1.1‖ ≤ M * R :=
          le_of_lt (lt_of_not_ge (show ¬ M * R ≤ ‖s.1.1‖ from hs.2))
        exact pow_le_pow_left₀ (norm_nonneg _) hn 2
      _ = (M * R) ^ 2 * μ.real (E \ T) := by rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ (M * R) ^ 2 * (q * t ^ v) := mul_le_mul_of_nonneg_left hmass (sq_nonneg _)
      _ = M ^ 2 * (q * t ^ v * R ^ 2) := by ring
      _ ≤ M ^ 2 * ((δ / (2 * M ^ 2)) * P) := mul_le_mul_of_nonneg_left (hne p hp) (sq_nonneg _)
      _ = (δ / 2) * P := by field_simp [hM.ne']
  have hdis : Disjoint (E \ T) (E ∩ T) :=
    Set.disjoint_left.mpr (fun _ hs hs' => hs.2 hs'.2)
  have hsplit := setIntegral_union hdis (heM.inter htM) hi.restrict hi.restrict
  rw [sdiff_union_inter] at hsplit
  change (∫ s in E, ‖s.1.1‖ ^ 2 ∂μ) ≤ δ * P
  rw [hsplit]
  linarith only [hlo, hhi]

end Journal.Profitable
