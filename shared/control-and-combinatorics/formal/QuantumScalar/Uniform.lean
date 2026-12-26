import QuantumScalar.Finite

namespace Journal.QuantumScalar

open Journal.Gaussian Journal.Gaussian.Threshold
open Filter MeasureTheory Set
open scoped Topology

noncomputable section

/-- Shift parameter recovered from the actual height of a virtual plateau. -/
def modeShift (σ R H : ℝ) : ℝ := R * (H - 2 * σ * sourceLevel σ R)

theorem height_modeShift {σ R H : ℝ} (hR : 0 < R) :
    height σ R (modeShift σ R H) = H := by
  unfold height modeShift
  rw [mul_div_cancel_left₀ _ hR.ne']
  ring

private theorem effectiveWeight_close {σ R ω c h δ : ℝ} (ha : 1 ≤ signalRadius σ)
    (hω : 0 ≤ ω) (hω₁ : ω ≤ 1) (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1)
    (hc : |c - 1| ≤ δ) (hh : |h / R - signalRadius σ| ≤ δ) :
    |effectivePenaltyWeight σ R (ω * c) h - ω| ≤ 7 * δ := by
  let a := signalRadius σ
  let q := (h / R) / a
  have ha₀ : 0 < a := zero_lt_one.trans_le ha
  have hq : |q - 1| ≤ δ := by
    have he : q - 1 = (h / R - a) / a := by unfold q; field_simp [ha₀.ne']
    rw [he, abs_div, abs_of_pos ha₀]
    exact (div_le_div_of_nonneg_right hh ha₀.le).trans (div_le_self hδ ha)
  have hq' := abs_le.mp hq
  have hc' := abs_le.mp hc
  have hlo : 0 ≤ 1 - δ := sub_nonneg.mpr hδ₁
  have hqlo : 1 - δ ≤ q := by linarith only [hq'.1]
  have hclo : 1 - δ ≤ c := by linarith only [hc'.1]
  have hqhi : q ≤ 1 + δ := by linarith only [hq'.2]
  have hchi : c ≤ 1 + δ := by linarith only [hc'.2]
  have hlow : (1 - δ) ^ 3 ≤ c * q ^ 2 := by
    rw [pow_succ, mul_comm]
    exact mul_le_mul hclo (pow_le_pow_left₀ hlo hqlo 2) (sq_nonneg _) (hlo.trans hclo)
  have hhigh : c * q ^ 2 ≤ (1 + δ) ^ 3 := by
    rw [show (1 + δ) ^ 3 = (1 + δ) * (1 + δ) ^ 2 by ring]
    exact mul_le_mul hchi (pow_le_pow_left₀ (hlo.trans hqlo) hqhi 2) (sq_nonneg _) (by positivity)
  have hbern := one_add_mul_sub_le_pow (a := 1 - δ) (by linarith : -1 ≤ 1 - δ) 3
  norm_num at hbern
  have hδ₂ : δ ^ 2 ≤ δ := by nlinarith only [mul_nonneg hδ (sub_nonneg.mpr hδ₁)]
  have hδ₃ : δ ^ 3 ≤ δ := by
    have h := mul_le_mul_of_nonneg_right hδ₂ hδ
    nlinarith only [h, hδ₂]
  have hunscaled : |c * q ^ 2 - 1| ≤ 7 * δ := by
    apply abs_le.mpr
    constructor
    · linarith only [hbern, hlow, hδ]
    · nlinarith only [hhigh, hδ₂, hδ₃]
  have he : effectivePenaltyWeight σ R (ω * c) h - ω = ω * (c * q ^ 2 - 1) := by
    unfold effectivePenaltyWeight q a
    rw [div_pow]
    ring
  rw [he, abs_mul, abs_of_nonneg hω]
  exact (mul_le_mul_of_nonneg_left hunscaled hω).trans (mul_le_of_le_one_left (by positivity) hω₁)

/-- One tolerance controls the height of the plateau, the scalar loss
endpoint, the log mass, and a common multiplier near ω. -/
theorem eventually_scalar_comparison_at_heights {σ ε ω u : ℝ}
    (hσ : 1 / 2 < σ) (hε : 0 < ε) (hω : 0 < ω) (hω₁ : ω ≤ 1)
    (hu : weightedScalarMaximum σ ω < u) :
    ∃ δ > (0 : ℝ), δ < 1 ∧ ∀ᶠ t in cheapLimit,
      let R := observationScale t
      0 < t ∧ t < 1 ∧ 0 < R ∧ 0 < sourceLevel σ R / R ∧
      ∀ H h m c : ℝ, 0 ≤ m → |H / R - signalRadius σ| ≤ δ →
        |h / R - signalRadius σ| ≤ δ → Real.log m ≤ δ * R ^ 2 → |c - 1| ≤ δ →
        0 ≤ H ∧ 0 ≤ h ∧ 0 ≤ c ∧
          finiteGain σ ε R m (modeShift σ R H) (effectivePenaltyWeight σ R (ω * c) h) < u := by
  obtain ⟨Δ, hΔ, hscalar⟩ := scalarComparison_cheapLimit hσ hε hω hu
  let δ := min (Δ / 8) (1 / 4)
  have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδΔ : δ ≤ Δ / 8 := min_le_left _ _
  have hδq : δ ≤ 1 / 4 := min_le_right _ _
  have hδ₁ : δ < 1 := by linarith only [hδq]
  refine ⟨δ, hδ, hδ₁, ?_⟩
  let a := signalRadius σ
  have ha : 2 < a := signalRadius_gt_two hσ
  have ht : ∀ᶠ t in cheapLimit, 0 < t ∧ t < 1 :=
    eventually_cheapLimit_iff.mpr ⟨1, zero_lt_one, fun _ ht ht1 => ⟨ht, ht1⟩⟩
  have hbase : ∀ᶠ t in cheapLimit,
      |2 * σ * (sourceLevel σ (observationScale t) / observationScale t) - a| < Δ / 2 := by
    have hlim := ((sourceLevel_div_tendsto σ).comp observationScale_tendsto).const_mul (2 * σ)
    rw [sourceSlope_height] at hlim
    filter_upwards [hlim.eventually (Metric.ball_mem_nhds a (half_pos hΔ))] with t h
    simpa only [Metric.mem_ball, Real.dist_eq, Function.comp_def] using h
  have hbR : ∀ᶠ t in cheapLimit, 0 < sourceLevel σ (observationScale t) / observationScale t :=
    (tendsto_order.mp ((sourceLevel_div_tendsto σ).comp observationScale_tendsto)).1 0 (rareSlope_pos hσ)
  filter_upwards [hscalar, ht, hbase, hbR,
    observationScale_tendsto.eventually (eventually_gt_atTop (0 : ℝ))] with t hs ht hbase hb hR
  refine ⟨ht.1, ht.2, hR, hb, ?_⟩
  intro H h m c hm hH hh hlog hc
  let R := observationScale t
  let z := modeShift σ R H
  have hp (v : ℝ) (hv : |v / R - a| ≤ δ) : 0 ≤ v := by
    have hv' := (abs_le.mp hv).1
    have hn : 0 ≤ v / R := by linarith only [ha, hδq, hv']
    simpa only [zero_mul] using (le_div_iff₀ hR).mp hn
  have hz : |z| ≤ Δ * R ^ 2 := by
    have habs := abs_sub_le (H / R) a (2 * σ * (sourceLevel σ R / R))
    rw [abs_sub_comm a] at habs
    have h : |H / R - 2 * σ * (sourceLevel σ R / R)| ≤ Δ := by
      linarith only [habs, hH, hbase, hδΔ, hΔ]
    have heq : z = (H / R - 2 * σ * (sourceLevel σ R / R)) * R ^ 2 := by
      unfold z modeShift
      field_simp [hR.ne']
    rw [heq, abs_mul, abs_of_nonneg (sq_nonneg R)]
    exact mul_le_mul_of_nonneg_right h (sq_nonneg R)
  have hlog' := hlog.trans (mul_le_mul_of_nonneg_right
    (by linarith only [hδΔ, hΔ] : δ ≤ Δ) (sq_nonneg R))
  have hw := effectiveWeight_close (by linarith only [ha]) hω.le hω₁ hδ.le hδ₁.le hc hh
  exact ⟨hp H hH, hp h hh, by linarith only [(abs_le.mp hc).1, hδq],
    hs m z _ hm hlog' hz (hw.trans (by linarith only [hδΔ, hΔ]))⟩

/-- Uniform scalar comparison for controlled physical contributions. The
penalties have common weight ω times the supplied near-one multiplier. -/
theorem eventually_controlledGain_le {σ ε ω u : ℝ}
    (hσ : 1 / 2 < σ) (hε : 0 < ε) (hω : 0 < ω) (hω₁ : ω ≤ 1)
    (hu : weightedScalarMaximum σ ω < u) :
    ∃ δ > (0 : ℝ), δ < 1 ∧ ∀ᶠ t in cheapLimit,
      let R := observationScale t
      let Q := t * rareMassScale σ t
      ∀ (H h m c E C A : ℝ) (f v : ℝ → ℝ),
        |H / R - signalRadius σ| ≤ δ → |h / R - signalRadius σ| ≤ δ →
        Real.log m ≤ δ * R ^ 2 → |c - 1| ≤ δ →
        DensityBound σ R f → (∫ s, f s = m) →
        Measurable v → (∀ y ∈ observationWindow σ ε R, v y ∈ Icc 0 h) →
        E ≤ Q * virtualEffort σ R (modeShift σ R H) f →
        (ω * c) * centralRisk σ ε R v ≤ C →
        (ω * c) * rareRisk σ ε R m (modeShift σ R H) h v ≤ A →
        E - C - A ≤ u * t * rareMassScale σ t := by
  obtain ⟨δ, hδ, hδ₁, h⟩ := eventually_scalar_comparison_at_heights hσ hε hω hω₁ hu
  refine ⟨δ, hδ, hδ₁, ?_⟩
  filter_upwards [h] with t ht
  obtain ⟨ht₀, ht₁, hR, hb, hs⟩ := ht
  dsimp only
  intro H h m c E C A f v hH hh hlog hc hf hmass hv hclip hE hC hA
  have hm : 0 ≤ m := hmass ▸ integral_nonneg_of_ae (hf.bounded.mono fun _ h => h.1)
  obtain ⟨hH₀, hh₀, hc₀, hfin⟩ := hs H h m c hm hH hh hlog hc
  have hheight : 0 ≤ height σ (observationScale t) (modeShift σ (observationScale t) H) := by
    rw [height_modeShift hR]
    exact hH₀
  have hbound := controlledGain_le_finiteGain hσ hε.le ht₀ ht₁ hm hh₀ (mul_nonneg hω.le hc₀)
    hb hheight hf hmass hv hclip hE hC hA
  refine hbound.trans ?_
  have hscale : 0 ≤ t * rareMassScale σ t := mul_nonneg ht₀.le (div_pos (phi_pos _) hR).le
  have hle := mul_le_mul_of_nonneg_left hfin.le hscale
  convert hle using 1
  ring

#print axioms eventually_scalar_comparison_at_heights
#print axioms eventually_controlledGain_le

end
end Journal.QuantumScalar
