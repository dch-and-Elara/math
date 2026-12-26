import QuantumGeometry.Bins
import Testing.Measurements
import QuantumTest.Rate

namespace Journal.QuantumGeometry

open Journal.Gaussian Journal.Profitable Journal.Comparison Journal.SectorGrid
open Journal.Testing Journal.KernelBound
open MeasureTheory Set Filter
open scoped ENNReal

noncomputable section

variable {d n : ℕ}

/-- The sender-mark event with signals in the given union of physical cells.
Its transcript preimage is exactly the corresponding part of retainedEvent. -/
def testMarks (d : ℕ) (σ η ε t : ℝ) (S : Set (Signal d)) : Set (SenderMark d) :=
  retainedMark d σ η ε t ∩ Prod.snd ⁻¹' S

theorem testMarks_preimage (d : ℕ) (σ η ε t : ℝ) (S : Set (Signal d)) :
    senderMark ⁻¹' testMarks d σ η ε t S =
      retainedEvent d σ η ε t ∩ (fun q : Transcript d => q.2.1) ⁻¹' S := rfl

private theorem testMarks_measurable_discarded {σ η ε t : ℝ} {S : Set (Signal d)}
    (hS : MeasurableSet S) :
    MeasurableSet (testMarks d σ η ε t S) ∧
      testMarks d σ η ε t S ⊆ Localization.discarded (affineSlope σ t) (observationScale t / 4) := by
  refine ⟨(retainedMark_measurable d σ η ε t).inter (hS.preimage measurable_snd), ?_⟩
  intro m hm
  exact hm.1.1.1

/-- The measurable sender-mark, discarded-region, and center-distance
premises for the static tracking test, obtained from a physical cell union. -/
theorem testMarks_ready {σ η ε t r : ℝ} {S : Set (Signal d)} (hS : MeasurableSet S)
    {c : Signal d} (hnear : ∀ u ∈ S, dist u c ≤ r * observationScale t) :
    MeasurableSet (testMarks d σ η ε t S) ∧
      testMarks d σ η ε t S ⊆
        Localization.discarded (affineSlope σ t) (observationScale t / 4) ∧
      ∀ m ∈ testMarks d σ η ε t S, dist m.2 c ≤ r * observationScale t := by
  have h := testMarks_measurable_discarded (σ := σ) (η := η) (ε := ε) (t := t) hS
  exact ⟨h.1, h.2, fun m hm => hnear m.2 hm.2⟩

/-- Feed either observation ball directly to the QuantumTest static tracking
comparison on the actual retained sender marks. -/
theorem static_tracking_on_test_ball {σ η ε t b L : ℝ} (p : NonSignalingPolicy d)
    {S : Set (Signal d)} (hS : MeasurableSet S) {c : Signal d}
    (hgeom : ∀ u ∈ S, ∀ y ∈ Metric.ball c b, ‖y - u‖ ≤ L) :
    Localization.gaussianFloor d L *
      (∫⁻ y in Metric.ball c b, QuantumTest.staticTrackingOn σ p (testMarks d σ η ε t S) y) ≤
        Localization.discardedTracking σ (affineSlope σ t) (observationScale t / 4) p := by
  obtain ⟨hM, hD⟩ := testMarks_measurable_discarded (σ := σ) (η := η) (ε := ε) (t := t) hS
  exact QuantumTest.static_tracking_mul_floor_le σ _ _ p hM Metric.isOpen_ball.measurableSet hD
    (fun m hm y hy => hgeom m.2 hm.2 y hy)

/-- The same subunit radius gives a uniform static testing exponent for either
geometry. The physical cells and the observation center may be chosen later. -/
theorem eventually_static_test_from_geometry (d : ℕ) {σ D γ : ℝ}
    (hσ : 1 / 2 < σ) (hD : 0 < D) (hgap : signalRadius σ * D < 2) (hγ : 0 < γ) :
    ∃ β > (0 : ℝ), ∀ᶠ t in cheapLimit,
      ∀ p : NonSignalingPolicy d, NearGain σ γ t p →
      ∀ (η ε : ℝ) (S : Set (Signal d)) (c : Signal d), MeasurableSet S →
        (∀ u ∈ S, dist u c ≤ noiseRadius σ D * observationScale t) →
        ∃ y ∈ Metric.ball c 1, QuantumTest.staticTrackingOn σ p (testMarks d σ η ε t S) y ≤
          ENNReal.ofReal (rareMassScale σ t * t ^ β) := by
  have H := observation_constants hσ hD hgap
  obtain ⟨β, hβ, h⟩ := QuantumTest.eventually_exists_staticTrackingOn_le_large_variance
    d hσ hγ H.2.2.1 H.2.2.2.1
  refine ⟨β, hβ, ?_⟩
  filter_upwards [h] with t ht
  intro p hp η ε S c hS hnear
  obtain ⟨hM, hD, hB⟩ := testMarks_ready (σ := σ) (η := η) (ε := ε) hS hnear
  exact ht p hp c _ hM hD hB

/-- The uniform observation geometry supplies the likelihood floor in the
original channel density. -/
theorem gaussian_floor_on_test_ball {S : Set (Signal d)} {c : Signal d} {b L : ℝ}
    (hgeom : ∀ u ∈ S, ∀ y ∈ Metric.ball c b, ‖y - u‖ ≤ L) :
    ∀ u ∈ S, ∀ y ∈ Metric.ball c b, Localization.gaussianFloor d L ≤ noiseLikelihood (y - u) :=
  fun u hu y hy => Localization.gaussianFloor_le_likelihood (hgeom u hu y hy)

/-- Use the left readout ball as the first outcome in the original Born-rule
test. The two sector errors have the same physical squared-distance weight. -/
theorem cross_sector_born_readout {g R ρ : ℝ} (hg : 0 < g) (hR : 0 < R)
    (C : Sectors d g ρ) {i j : Fin C.count} (hij : i ≠ j)
    {c₁ c₂ : Signal d} (hc₁ : R⁻¹ • c₁ ∈ C.cell i) (hc₂ : R⁻¹ • c₂ ∈ C.cell j)
    {S₁ S₂ : Set (Signal d)} (hM₁ : MeasurableSet S₁) (hM₂ : MeasurableSet S₂)
    (hS₁ : ∀ u ∈ S₁, dist u c₁ ≤ g / 8 * R)
    (hS₂ : ∀ u ∈ S₂, dist u c₂ ≤ g / 8 * R)
    (p : FiniteQuantumPolicy d n) (x₁ x₂ y : Signal d) :
    let F := p.bob.outcome y (readoutBall c₁ g R)
    IsEffect F ∧
      ENNReal.ofReal ((g / 8 * R) ^ 2) * ENNReal.ofReal
        (tracePair (p.alice.outcome x₁ S₁) (1 - F) + tracePair (p.alice.outcome x₂ S₂) F) ≤
        staticCellTracking p x₁ y S₁ + staticCellTracking p x₂ y S₂ := by
  have hcentres := sector_centres_dist_lower hR C hij hc₁ hc₂
  obtain ⟨h₁, h₂⟩ := binary_readout_sq_gaps hg hR hcentres hS₁ hS₂
  exact midpoint_test_errors_of_tracking p x₁ x₂ y hM₁ hM₂ (readoutBall_measurable c₁ g R) h₁ h₂

#print axioms testMarks_ready
#print axioms static_tracking_on_test_ball
#print axioms eventually_static_test_from_geometry
#print axioms gaussian_floor_on_test_ball
#print axioms cross_sector_born_readout

end
end Journal.QuantumGeometry
