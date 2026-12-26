import WindowSeparation.Geometry

namespace Journal.WindowSeparation

open Gaussian Gaussian.Threshold Window Filter MeasureTheory Set
open scoped ENNReal Topology

variable {d : ℕ} {ι : Type*}

/-- Any finite collection of physical windows has a measurable union. -/
theorem crossoverWindow_biUnion_finite_measurable (s : Set ι) (hs : s.Finite)
    (u : ι → Signal d) (Y b r : ℝ) :
    MeasurableSet (⋃ i ∈ s, crossoverWindow (u i) Y b r) :=
  MeasurableSet.biUnion hs.countable fun i _ => crossoverWindow_measurable (u i) Y b r

theorem crossoverWindow_biUnion_measurable (s : Finset ι)
    (u : ι → Signal d) (Y b r : ℝ) :
    MeasurableSet (⋃ i ∈ s, crossoverWindow (u i) Y b r) :=
  MeasurableSet.biUnion s.countable_toSet fun i _ => crossoverWindow_measurable (u i) Y b r

/-- Central tracking on a disjoint union counts each observation exactly once.
This is an identity of extended nonnegative integrals. -/
theorem centralTrackingOn_crossoverWindow_biUnion (p : DeterministicPolicy d)
    (s : Finset ι) (u : ι → Signal d) (Y b r : ℝ)
    (hd : (s : Set ι).PairwiseDisjoint (fun i => crossoverWindow (u i) Y b r)) :
    centralTrackingOn p (⋃ i ∈ s, crossoverWindow (u i) Y b r) =
      ∑ i ∈ s, centralTrackingOn p (crossoverWindow (u i) Y b r) := by
  unfold centralTrackingOn
  exact lintegral_biUnion_finset hd (fun i _ => crossoverWindow_measurable (u i) Y b r) _

/-- In the actual tariff limit, the finitely many directional contributions
sum exactly on their union and are jointly bounded by central tracking on
the common annulus. -/
theorem centralTrackingOn_scaledWindow_eventually_sum (s : Finset ι) (u : ι → Signal d)
    {σ μ ρ : ℝ} (hσ : 1 / 2 < σ) (hμ : 0 < μ) (hρ : 0 < ρ)
    (hu : ∀ i ∈ s, ‖u i‖ = 1)
    (hsep : (s : Set ι).Pairwise fun i j => μ ≤ dist (u i) (u j)) :
    ∃ ε > (0 : ℝ), ∀ᶠ t in cheapLimit,
      let R := observationScale t
      let W := fun i => scaledWindow σ ε R (u i)
      MeasurableSet (⋃ i ∈ s, W i) ∧ (s : Set ι).PairwiseDisjoint W ∧
      ∀ p : DeterministicPolicy d,
        centralTrackingOn p (⋃ i ∈ s, W i) = ∑ i ∈ s, centralTrackingOn p (W i) ∧
          (∑ i ∈ s, centralTrackingOn p (W i)) ≤
            centralTrackingOn p (annulus d (crossoverSlope σ) ρ R) := by
  obtain ⟨ε, hε, h⟩ := crossoverWindow_eventually_annulus_disjoint d hσ hμ hρ
  refine ⟨ε, hε, ?_⟩
  filter_upwards [h] with t ht
  let R := observationScale t
  let W := fun i => scaledWindow σ ε R (u i)
  have hD : (s : Set ι).PairwiseDisjoint W := by
    intro i hi j hj hij
    exact ht.2 _ _ (hu i hi) (hu j hj) (hsep hi hj hij)
  have hU : (⋃ i ∈ s, W i) ⊆ annulus d (crossoverSlope σ) ρ R :=
    iUnion₂_subset fun i hi => ht.1 (u i) (hu i hi)
  have hmeas : MeasurableSet (⋃ i ∈ s, W i) :=
    crossoverWindow_biUnion_measurable s u _ _ _
  refine ⟨hmeas, hD, fun p => ?_⟩
  have heq : centralTrackingOn p (⋃ i ∈ s, W i) = ∑ i ∈ s, centralTrackingOn p (W i) :=
    centralTrackingOn_crossoverWindow_biUnion p s u _ _ _ hD
  refine ⟨heq, ?_⟩
  rw [← heq]
  exact lintegral_mono_set hU

#print axioms centralTrackingOn_crossoverWindow_biUnion
#print axioms centralTrackingOn_scaledWindow_eventually_sum

end Journal.WindowSeparation
