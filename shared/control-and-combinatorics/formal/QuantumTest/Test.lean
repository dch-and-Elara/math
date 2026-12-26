import QuantumTest.Rate
import QuantumTest.SmallVariance
import Testing.Bins

namespace Journal.QuantumTest

open Gaussian Comparison Journal.Localization Testing MeasureTheory Filter Set Metric
open scoped ENNReal

noncomputable section

variable {d n : ℕ}

/-- Deep-ball static testing uniformly for every positive source scale and
positive gain threshold. -/
theorem eventually_exists_staticTrackingOn_le (d : ℕ) {σ γ r : ℝ}
    (hσ : 0 < σ) (hγ : 0 < γ) (hr : 0 < r) (hr₁ : r < 1) :
    ∃ β > (0 : ℝ), ∀ᶠ t in cheapLimit, ∀ p : NonSignalingPolicy d, NearGain σ γ t p →
      ∀ y₀ : Signal d, ∀ A : Set (SenderMark d), MeasurableSet A →
        A ⊆ Localization.discarded (affineSlope σ t) (observationScale t / 4) →
        (∀ m ∈ A, dist m.2 y₀ ≤ r * observationScale t) →
        ∃ y ∈ ball y₀ 1, staticTrackingOn σ p A y ≤ ENNReal.ofReal (rareMassScale σ t * t ^ β) := by
  by_cases hσ₁ : 1 / 2 < σ
  · exact eventually_exists_staticTrackingOn_le_large_variance d hσ₁ hγ hr hr₁
  · refine ⟨1, zero_lt_one, ?_⟩
    filter_upwards [eventually_not_nearGain_small_variance d hσ (le_of_not_gt hσ₁) hγ]
      with t h p hp
    exact (h p hp).elim

/-- A sender cell restricted to a source bin gives exactly the static
tracking integral used by the Born test. -/
theorem staticTrackingOn_quantum_rectangle (σ : ℝ) (p : FiniteQuantumPolicy d n)
    (y : Signal d) {T S : Set (Signal d)} (hT : MeasurableSet T) (hS : MeasurableSet S) :
    staticTrackingOn σ p.toNonSignaling (T ×ˢ S) y =
      ∫⁻ x in T, staticCellTracking p x y S ∂sourceLaw d σ := by
  rw [staticTrackingOn_eq_source σ p.toNonSignaling y (hT.prod hS), ← lintegral_indicator hT]
  refine lintegral_congr fun x => ?_
  by_cases hx : x ∈ T
  · have he : {uv : Signal d × Signal d | (x, uv.1) ∈ T ×ˢ S} = S ×ˢ univ := by
      ext uv
      simp [hx]
    rw [he, indicator_of_mem hx]
    rfl
  · have he : {uv : Signal d × Signal d | (x, uv.1) ∈ T ×ˢ S} = ∅ := by
      ext uv
      simp [hx]
    simp only [he, indicator_of_notMem hx, Measure.restrict_empty, lintegral_zero_measure]

/-- A single Born test can be charged to any enclosing sender-mark event. -/
theorem bin_test_error_le_staticTrackingOn (σ : ℝ) (p : FiniteQuantumPolicy d n) (y : Signal d)
    {A : Set (SenderMark d)} {T S U : Set (Signal d)}
    (hT : MeasurableSet T) (hS : MeasurableSet S) (hU : MeasurableSet U)
    (hsub : T ×ˢ S ⊆ A) {δ : ℝ} (hsep : ∀ u ∈ S, ∀ v ∈ U, δ ≤ ‖u - v‖ ^ 2) :
    ENNReal.ofReal δ * ENNReal.ofReal
        (Journal.KernelBound.tracePair (binState p.toFiniteQuantumMeasurements (sourceLaw d σ) S T)
          (p.bob.outcome y U)) ≤ staticTrackingOn σ p.toNonSignaling A y := by
  have h := bin_test_error_le_tracking p (sourceLaw d σ) y T hS hU hsep
  rw [← staticTrackingOn_quantum_rectangle σ p y hT hS] at h
  exact h.trans (staticTrackingOn_mono σ p.toNonSignaling y hsub)

/-- Two disjoint source–sender rectangles can use the same observation.
Their Born test charges consume the tracking budget on their union. -/
theorem two_bin_test_errors_le_staticTrackingOn (σ : ℝ) (p : FiniteQuantumPolicy d n) (y : Signal d)
    {A : Set (SenderMark d)} {T₁ T₂ S₁ S₂ U₁ U₂ : Set (Signal d)}
    (hT₁ : MeasurableSet T₁) (hT₂ : MeasurableSet T₂)
    (hS₁ : MeasurableSet S₁) (hS₂ : MeasurableSet S₂)
    (hU₁ : MeasurableSet U₁) (hU₂ : MeasurableSet U₂)
    (hdis : Disjoint (T₁ ×ˢ S₁) (T₂ ×ˢ S₂)) (hsub : (T₁ ×ˢ S₁) ∪ (T₂ ×ˢ S₂) ⊆ A)
    {δ : ℝ} (hsep₁ : ∀ u ∈ S₁, ∀ v ∈ U₁, δ ≤ ‖u - v‖ ^ 2)
    (hsep₂ : ∀ u ∈ S₂, ∀ v ∈ U₂, δ ≤ ‖u - v‖ ^ 2) :
    ENNReal.ofReal δ * ENNReal.ofReal
        (Journal.KernelBound.tracePair (binState p.toFiniteQuantumMeasurements (sourceLaw d σ) S₁ T₁)
          (p.bob.outcome y U₁)) +
      ENNReal.ofReal δ * ENNReal.ofReal
        (Journal.KernelBound.tracePair (binState p.toFiniteQuantumMeasurements (sourceLaw d σ) S₂ T₂)
          (p.bob.outcome y U₂)) ≤ staticTrackingOn σ p.toNonSignaling A y := by
  have h₁ := bin_test_error_le_staticTrackingOn σ p y hT₁ hS₁ hU₁
    (show T₁ ×ˢ S₁ ⊆ T₁ ×ˢ S₁ from Subset.rfl) hsep₁
  have h₂ := bin_test_error_le_staticTrackingOn σ p y hT₂ hS₂ hU₂
    (show T₂ ×ˢ S₂ ⊆ T₂ ×ˢ S₂ from Subset.rfl) hsep₂
  have h := add_le_add h₁ h₂
  rw [← staticTrackingOn_union σ p.toNonSignaling y (hT₂.prod hS₂) hdis] at h
  exact h.trans (staticTrackingOn_mono σ p.toNonSignaling y hsub)

end

end Journal.QuantumTest
