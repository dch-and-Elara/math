import AllPolicies.Moments
import PureFive.Main

namespace Journal.AllPolicies

open Journal.Gaussian
open scoped ENNReal

private theorem iInf_eq_iInf_subtype_of_finite_cost {P : Type*}
    (cost : P → ℝ≥0∞) (admissible : P → Prop)
    (hfinite : ∀ p, cost p < ⊤ → admissible p) :
    (⨅ p : P, cost p) = ⨅ p : Subtype admissible, cost p.1 := by
  apply le_antisymm
  · exact le_iInf fun p => iInf_le cost p.1
  · apply le_iInf
    intro p
    by_cases hp : cost p < ⊤
    · exact iInf_le (fun q : Subtype admissible => cost q.1) ⟨p, hfinite p hp⟩
    · rw [top_unique (le_of_not_gt hp)]
      exact le_top

/-- The physical cost infimum over all nonsignaling policies. -/
noncomputable def allNonsignalingValue (d : ℕ) (σ t : ℝ) : ℝ≥0∞ :=
  ⨅ p : NonSignalingPolicy d, policyCost σ t p

/-- The physical cost infimum over all normal tensor density policies. -/
noncomputable def allNormalDensityValue (d : ℕ) (σ t : ℝ) : ℝ≥0∞ :=
  ⨅ p : NormalDensityPolicy d, policyCost σ t p.toNonSignaling

/-- The physical cost infimum over all randomized classical policies. -/
noncomputable def allRandomizedValue (d : ℕ) (σ t : ℝ) : ℝ≥0∞ :=
  ⨅ p : RandomizedPolicy d, policyCost σ t p.toNonSignaling

theorem allNonsignalingValue_eq (d : ℕ) (σ : ℝ) {t : ℝ} (ht : 0 < t) :
    allNonsignalingValue d σ t = nonsignalingValue d σ t :=
  iInf_eq_iInf_subtype_of_finite_cost (policyCost (d := d) σ t) (FiniteActionMoments σ)
    (fun p => finiteActionMoments_of_policyCost_lt_top p ht)

theorem allNormalDensityValue_eq (d : ℕ) (σ : ℝ) {t : ℝ} (ht : 0 < t) :
    allNormalDensityValue d σ t = normalDensityValue d σ t :=
  iInf_eq_iInf_subtype_of_finite_cost
    (fun p : NormalDensityPolicy d => policyCost σ t p.toNonSignaling)
    (fun p => FiniteActionMoments σ p.toNonSignaling)
    (fun p => finiteActionMoments_of_policyCost_lt_top p.toNonSignaling ht)

theorem allRandomizedValue_eq (d : ℕ) (σ : ℝ) {t : ℝ} (ht : 0 < t) :
    allRandomizedValue d σ t = randomizedValue d σ t :=
  iInf_eq_iInf_subtype_of_finite_cost
    (fun p : RandomizedPolicy d => policyCost σ t p.toNonSignaling)
    (fun p => FiniteActionMoments σ p.toNonSignaling)
    (fun p => finiteActionMoments_of_policyCost_lt_top p.toNonSignaling ht)

/-- The four-dimensional physical trichotomy holds for the infima over all
policies in each of the three original strategy classes. -/
theorem gaussianPhysicalTrichotomy_allPolicies :
    ∃ σ₀ > (1 : ℝ) / 2, ∀ σ > σ₀, ∃ ε > (0 : ℝ), ∀ t, 0 < t → t < ε →
      allNonsignalingValue 4 σ t < allNormalDensityValue 4 σ t ∧
      allNormalDensityValue 4 σ t < allRandomizedValue 4 σ t := by
  obtain ⟨σ₀, hσ₀, h⟩ := gaussianPhysicalTrichotomy
  refine ⟨σ₀, hσ₀, fun σ hσ => ?_⟩
  obtain ⟨ε, hε, h₁⟩ := h σ hσ
  refine ⟨ε, hε, fun t ht htε => ?_⟩
  rw [allNonsignalingValue_eq 4 σ ht, allNormalDensityValue_eq 4 σ ht,
    allRandomizedValue_eq 4 σ ht]
  exact h₁ t ht htε

#print axioms allNonsignalingValue_eq
#print axioms allNormalDensityValue_eq
#print axioms allRandomizedValue_eq
#print axioms gaussianPhysicalTrichotomy_allPolicies

end Journal.AllPolicies
