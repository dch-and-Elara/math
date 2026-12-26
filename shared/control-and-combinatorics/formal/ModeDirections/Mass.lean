import ClassicalSets.Source
import Gaussian.PhysicalMass
import Localization.Asymptotic

namespace Journal.ModeDirections

open Journal.Gaussian Journal.Gaussian.Threshold Journal.ClassicalSets Journal.Coarse
  MeasureTheory Filter Set
open scoped Topology

universe u

variable {d : ℕ}

/-- The real mass of a source mode in units of the physical rare-mass scale. -/
noncomputable def normalizedModeMass (σ t : ℝ) (S : Set (Signal d)) : ℝ :=
  (sourceLaw d σ).real S / rareMassScale σ t

/-- The logarithm of a mode's relative mass is uniformly bounded above,
including the zero-mass case under Lean's `Real.log` convention. -/
theorem near_mode_log_mass (d : ℕ) {σ γ b : ℝ} (hσ : 1/2 < σ) (hγ : 0 < γ) (hb : 0 < b) :
    ∀ᶠ t in cheapLimit, ∀ (p : DeterministicPolicy d), NearGain σ γ t p.toNonSignaling →
      ∀ (η ε : ℝ) (S : Set (Signal d)), S ⊆ retainedSource σ η ε t p →
        0 ≤ normalizedModeMass σ t S ∧
          normalizedModeMass σ t S * rareMassScale σ t = (sourceLaw d σ).real S ∧
          Real.log (normalizedModeMass σ t S) ≤ b * observationScale t ^ 2 := by
  have ht' : ∀ᶠ t in cheapLimit, 0 < t ∧ t < 1 :=
    eventually_cheapLimit_iff.mpr ⟨1, zero_lt_one, fun _ ht₀ ht₁ => ⟨ht₀,ht₁⟩⟩
  have hrate := near_mass_sandwich d hσ hγ (show 0 < 2 * b by positivity)
  filter_upwards [ht', hrate] with t ht hrate
  intro p hp η ε S hS
  have hscale := Journal.Localization.observationScale_parameters ht.1 ht.2
  have hP : 0 < rareMassScale σ t := by
    rw [← sourceMass_eq]
    exact sourceMass_pos σ hscale.1
  have hmass : (sourceLaw d σ).real S ≤ discardedProbability σ t p.toNonSignaling :=
    (measureReal_mono hS (measure_ne_top _ _)).trans (retained_source_mass_le σ η ε t p)
  have hm₀ : 0 ≤ normalizedModeMass σ t S := div_nonneg measureReal_nonneg hP.le
  have hm₁ : normalizedModeMass σ t S ≤ t ^ (-(2 * b)) := by
    apply (div_le_iff₀ hP).mpr
    exact hmass.trans ((hrate p.toNonSignaling hp).2.trans_eq (mul_comm _ _))
  refine ⟨hm₀, div_mul_cancel₀ _ hP.ne', ?_⟩
  rcases hm₀.eq_or_lt with hm | hm
  · rw [← hm, Real.log_zero]
    exact mul_nonneg hb.le (sq_nonneg _)
  · calc
      _ ≤ Real.log (t ^ (-(2 * b))) := Real.log_le_log hm hm₁
      _ = _ := by rw [Real.log_rpow ht.1, hscale.2]; ring

theorem near_mode_masses (d : ℕ) {σ γ b : ℝ} (hσ : 1/2 < σ) (hγ : 0 < γ) (hb : 0 < b) :
    ∀ᶠ t in cheapLimit, ∀ (p : DeterministicPolicy d), NearGain σ γ t p.toNonSignaling →
      ∀ (η ε : ℝ) (I : Type u) (S : I → Set (Signal d)),
        (∀ i, S i ⊆ retainedSource σ η ε t p) →
        ∃ m : I → ℝ, ∀ i, 0 ≤ m i ∧ m i * rareMassScale σ t = (sourceLaw d σ).real (S i) ∧
          Real.log (m i) ≤ b * observationScale t ^ 2 := by
  filter_upwards [near_mode_log_mass d hσ hγ hb] with t ht
  intro p hp η ε I S hS
  exact ⟨fun i => normalizedModeMass σ t (S i), fun i => ht p hp η ε (S i) (hS i)⟩

#print axioms near_mode_log_mass
#print axioms near_mode_masses

end Journal.ModeDirections
