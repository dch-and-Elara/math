import ClassicalSets.Source
import Gaussian.PhysicalRetention

namespace Journal.ClassicalSets

open Gaussian Coarse Filter
open scoped Topology

variable {d : ℕ}

/-- The central term of the physical penalty is carried directly into the
deterministic inequality. -/
theorem retainedPenalty_eq (σ η ε t : ℝ) (p : DeterministicPolicy d)
    (hm : FiniteActionMoments σ p.toNonSignaling) :
    retainedPenalty σ t p.toNonSignaling (Profitable.retainedEvent d σ η ε t) =
      (1 - t ^ (1 / 4 : ℝ)) *
        keptTrackingSquare σ (affineSlope σ t) (Posterior.gain (affineSlope σ t * σ))
          (observationScale t / 4) p.toNonSignaling +
      (Concentration.sourceTracking σ p (retainedSource σ η ε t p)).toReal := by
  unfold retainedPenalty
  dsimp only
  rw [retained_tracking_eq σ η ε t p hm]

/-- The physical retention inequality for the cost of the original
deterministic policy, with the retained gain and tracking on the source. -/
theorem physical_retention (d : ℕ) {σ : ℝ} (hσ : 1 / 2 < σ) :
    ∃ η > (0 : ℝ), η < 1 ∧ ∀ γ > (0 : ℝ), ∀ ε > (0 : ℝ), ε < 1 / 8 →
      ∀ δ > (0 : ℝ), ∀ᶠ t in cheapLimit, ∀ p : DeterministicPolicy d,
        NearGain σ γ t p.toNonSignaling →
        let S := retainedSource σ η ε t p
        let a := affineSlope σ t
        (affineValue d σ t).toReal - (policyCost σ t p.toNonSignaling).toReal +
          ((1 - t ^ (1 / 4 : ℝ)) *
            keptTrackingSquare σ a (Posterior.gain (a * σ)) (observationScale t / 4) p.toNonSignaling +
          (Concentration.sourceTracking σ p S).toReal) ≤
          Replacement.effortGain σ t p.sender S + δ * (t * rareMassScale σ t) := by
  obtain ⟨η, hη, hη₁, hret⟩ := Gaussian.physical_retention d hσ
  refine ⟨η, hη, hη₁, ?_⟩
  intro γ hγ ε hε hε₁ δ hδ
  filter_upwards [hret γ hγ ε hε hε₁ δ hδ] with t ht
  intro p hp
  have h := ht p.toNonSignaling hp
  dsimp only at h ⊢
  rw [retainedPenalty_eq σ η ε t p hp.moments, retained_effort_eq σ η ε t p] at h
  exact h

end Journal.ClassicalSets
