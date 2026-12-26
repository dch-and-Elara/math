import Threshold.Uniform
import Threshold.PhysicalScalar
import Threshold.Tail

namespace Journal.Gaussian.Threshold

open Filter MeasureTheory Set
open scoped Topology BigOperators

noncomputable def windowQuadraticRisk (σ ε R m z h : ℝ) (v : ℝ → ℝ) : ℝ :=
  ∫ y in Icc (observationLevel σ R - ε * R) (observationLevel σ R + ε * R),
    phi y * v y ^ 2 + (m * sourceMass σ R * phi (y - height σ R z)) * (h - v y) ^ 2

noncomputable def effectivePenaltyWeight (σ R β h : ℝ) : ℝ :=
  β * (h / R) ^ 2 / signalRadius σ ^ 2

/-- The local scalar objective bounds a real projected Gaussian subdensity and a
receiver with square-integrable loss on the retained observation window. -/
theorem projectedGain_le_finiteGain {σ ε R m z β h : ℝ} (hσ : 1 / 2 < σ) (hε : 0 ≤ ε)
    (hR : 0 < R) (hm : 0 < m) (hb : 0 < sourceLevel σ R / R) (hβ : 0 ≤ β)
    (hheight : 0 ≤ height σ R z) (f v : ℝ → ℝ)
    (hf : Integrable f) (hxf : Integrable fun x => x * f x) (hmass : ∫ x, f x = m)
    (hbound : ∀ᵐ x ∂volume, 0 ≤ f x ∧ f x ≤ sourceDensity σ R x)
    (hv : IntegrableOn (fun y => phi y * v y ^ 2 +
       (m * sourceMass σ R * phi (y - height σ R z)) * (h - v y) ^ 2)
       (Icc (observationLevel σ R - ε * R) (observationLevel σ R + ε * R))) :
    height σ R z / R * (∫ x, (2 * σ * x - z) * f x) -
      β * (windowQuadraticRisk σ ε R m z h v / (tariff R * sourceMass σ R)) ≤
        finiteGain σ ε R m z (effectivePenaltyWeight σ R β h) := by
  have he := gaussianSource_effort_le (show 0 ≤ σ by linarith) hR hb hm hheight f hf hxf hmass hbound
  have hp := mul_le_mul_of_nonneg_left (physical_window_loss_lower hε hR hm.le v h hv) hβ
  have ha : signalRadius σ ≠ 0 := by linarith [signalRadius_gt_two hσ]
  unfold finiteGain effectivePenaltyWeight
  rw [div_mul_cancel₀ _ (pow_ne_zero _ ha)]
  exact sub_le_sub he (by simpa [windowQuadraticRisk, mul_assoc] using hp)

theorem effectivePenaltyWeight_tendsto {ι : Type*} {l : Filter ι} {R β h : ι → ℝ} {σ ω : ℝ}
    (hσ : 1 / 2 < σ) (hβ : Tendsto β l (𝓝 ω))
    (hh : Tendsto (fun n => h n / R n) l (𝓝 (signalRadius σ))) :
    Tendsto (fun n => effectivePenaltyWeight σ (R n) (β n) (h n)) l (𝓝 ω) := by
  have ha : signalRadius σ ≠ 0 := by linarith [signalRadius_gt_two hσ]
  have hlim := (hβ.mul (hh.pow 2)).div_const (signalRadius σ ^ 2)
  rw [mul_div_cancel_right₀ ω (pow_ne_zero 2 ha)] at hlim
  exact hlim

theorem classicalScalarComparison {σ ε u : ℝ}
    (hσ : 1 / 2 < σ) (hε : 0 < ε) (hu : gaussianScalarMaximum σ < u) :
    ∃ δ > 0, ∀ᶠ t in cheapLimit, ∀ m z w : ℝ,
      0 ≤ m → Real.log m ≤ δ * observationScale t ^ 2 → |z| ≤ δ * observationScale t ^ 2 →
      |w - 1| ≤ δ → finiteGain σ ε (observationScale t) m z w < u := by
  exact scalarComparison_cheapLimit hσ hε zero_lt_one (by simpa only [weightedScalarMaximum_one] using hu)

theorem quantumScalarComparisonFactor {σ ω : ℝ} (hσ : 1 / 2 < σ) (hω : 0 < ω) :
    weightedScalarMaximum σ ω / (ω * gaussianScalarMaximum σ) =
      quantumAveragingFactor (penaltyExponent σ) (1 - ω) := by
  have hmax := (gaussianScalarMaximum_spec hσ).1
  rw [quantumAveragingFactor_eq _ _ (by linarith), show 1 - (1 - ω) = ω by ring]
  unfold weightedScalarMaximum
  field_simp [hω.ne', hmax.ne']

theorem quantumScalarComparisonFactor_tendsto {σ : ℝ} (hσ : 1 / 2 < σ) :
    Tendsto (fun δ => weightedScalarMaximum σ (1 - δ) /
      ((1 - δ) * gaussianScalarMaximum σ)) cheapLimit (𝓝 1) := by
  apply (quantumAveragingFactor_tendsto (penaltyExponent σ)).congr'
  filter_upwards [eventually_cheapLimit_iff.mpr ⟨1, zero_lt_one, fun _ _ h => h⟩] with δ hδ
  have h := quantumScalarComparisonFactor hσ (sub_pos.mpr hδ)
  rw [show 1 - (1 - δ) = δ by ring] at h
  exact h.symm

/-- Summation over arbitrary finite cell families preserves the common scalar
bound with the actual total cell weight. -/
theorem sum_weightedScalarBound {I : Type*} (cells : Finset I) (s gain : I → ℝ) {u : ℝ}
    (hweight : ∀ i ∈ cells, 0 ≤ s i) (hgain : ∀ i ∈ cells, gain i ≤ u) :
    (∑ i ∈ cells, s i * gain i) ≤ (∑ i ∈ cells, s i) * u := by
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hgain i hi) (hweight i hi)

end Journal.Gaussian.Threshold
