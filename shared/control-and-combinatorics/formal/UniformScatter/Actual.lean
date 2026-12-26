import Concentration.Asymptotic
import Concentration.Discarded
import Gaussian.PhysicalMass
import Gaussian.LocalBudget

namespace Journal.UniformScatter

open Gaussian Gaussian.Threshold Concentration Coarse Exclusion Comparison
  Posterior Filter MeasureTheory Metric Set
open scoped ENNReal Topology

set_option maxRecDepth 4096
set_option maxHeartbeats 1100000

noncomputable section

variable {d : ℕ}

/-- The points removed from the source component are precisely those whose
sender actions lie too far from the barycenter of that component's signal law. -/
theorem farSource_eq_sender_deviation (σ : ℝ) (p : DeterministicPolicy d)
    (S : Set (Signal d)) (ε : ℝ) :
    farSource σ p S ε =
      {x | x ∈ S ∧ ε < ‖p.sender x - mean (signalMeasure σ p S)‖} := rfl

private theorem sourceTracking_empty (σ : ℝ) (p : DeterministicPolicy d) :
    sourceTracking σ p ∅ = 0 := by simp [sourceTracking]

/-- Uniform form of the concentration estimate. A counterexample at any
tariff can be selected as a tariff-dependent test, so the trajectory theorem
also rules out counterexamples uniformly. -/
theorem farSource_eventually_mass_le_of_budget (d : ℕ) (σ : ℝ) {ρ ζ ε C δ : ℝ}
    (hgap : ρ^2 + 2*ζ + ε < 1) (hC : 0 ≤ C) (hδ : 0 < δ) (k j : ℕ) :
    ∀ᶠ t in cheapLimit,
      ∀ (p : DeterministicPolicy d) (S : Set (Signal d)) (z : Signal d),
        MeasurableSet S →
        (∀ᵐ x ∂(sourceLaw d σ).restrict S,
          p.sender x ∈ closedBall z (ρ * observationScale t)) →
        sourceTracking σ p S ≤
          ENNReal.ofReal (C * (t^(1-ε) * rareMassScale σ t * observationScale t^k)) →
        (sourceLaw d σ).real (farSource σ p S (t^ζ)) ≤
          δ * rareMassScale σ t / observationScale t^j := by
  classical
  let Test := DeterministicPolicy d × Set (Signal d) × Signal d
  let bad (t : ℝ) (w : Test) : Prop :=
    MeasurableSet w.2.1 ∧
      (∀ᵐ x ∂(sourceLaw d σ).restrict w.2.1,
        w.1.sender x ∈ closedBall w.2.2 (ρ * observationScale t)) ∧
      sourceTracking σ w.1 w.2.1 ≤
        ENNReal.ofReal (C * (t^(1-ε) * rareMassScale σ t * observationScale t^k)) ∧
      ¬ ((sourceLaw d σ).real (farSource σ w.1 w.2.1 (t^ζ)) ≤
        δ * rareMassScale σ t / observationScale t^j)
  let pick (t : ℝ) : Test :=
    if hw : ∃ w, bad t w then hw.choose else (zeroDeterministicPolicy d, ∅, 0)
  let p (t : ℝ) := (pick t).1
  let S (t : ℝ) := (pick t).2.1
  let z (t : ℝ) := (pick t).2.2
  have hchosen (t : ℝ) (h : ∃ w, bad t w) : bad t (pick t) := by
    simpa only [pick, dite_eq_left h] using h.choose_spec
  have hvalid (t : ℝ) : MeasurableSet (S t) ∧
      (∀ᵐ x ∂(sourceLaw d σ).restrict (S t),
        (p t).sender x ∈ closedBall (z t) (ρ * observationScale t)) ∧
      sourceTracking σ (p t) (S t) ≤
        ENNReal.ofReal (C * (t^(1-ε) * rareMassScale σ t * observationScale t^k)) := by
    by_cases h : ∃ w, bad t w
    · obtain ⟨hS, hball, hcost, _⟩ := hchosen t h
      exact ⟨hS, hball, hcost⟩
    · have hS : S t = ∅ := by simp [S, pick, h]
      rw [hS, sourceTracking_empty]
      exact ⟨MeasurableSet.empty, by simp, zero_le⟩
  have hlim := farSource_mass_tendsto σ p S z hgap hC k
    (Eventually.of_forall fun t => (hvalid t).1)
    (Eventually.of_forall fun t => (hvalid t).2.1)
    (Eventually.of_forall fun t => (hvalid t).2.2) j
  filter_upwards [hlim.eventually (Iio_mem_nhds hδ),
    observationScale_tendsto.eventually (eventually_gt_atTop 0)] with t hm hR
  intro p₀ S₀ z₀ hS₀ hball₀ hcost₀
  by_contra hn
  have hw : ∃ w, bad t w := ⟨(p₀, S₀, z₀), hS₀, hball₀, hcost₀, hn⟩
  have hP : 0 < rareMassScale σ t := sourceMass_pos σ hR
  have hlt : observationScale t^j *
      (sourceLaw d σ).real (farSource σ (p t) (S t) (t^ζ)) / rareMassScale σ t < δ := hm
  have hb := (div_lt_iff₀ hP).mp hlt
  apply (hchosen t hw).2.2.2
  apply (le_div_iff₀ (pow_pos hR j)).mpr
  rw [mul_comm]
  exact hb.le

/-- The physical tracking budget of a discarded source component, expressed
in terms of the rare-mass scale instead of the discarded probability. -/
theorem near_sourceTracking_eventually_le (d : ℕ) {σ γ ε : ℝ}
    (hσ : 1/2 < σ) (hγ : 0 < γ) (hε : 0 < ε) :
    ∃ K > (0 : ℝ), ∀ᶠ t in cheapLimit,
      ∀ (p : DeterministicPolicy d) (S : Set (Signal d)), NearGain σ γ t p.toNonSignaling →
        MeasurableSet S →
        (∀ x ∈ S, observationScale t / 4 < ‖p.sender x - affineSlope σ t • x‖) →
        sourceTracking σ p S ≤
          ENNReal.ofReal (K * (t^(1-ε) * rareMassScale σ t * observationScale t^2)) := by
  obtain ⟨K, hK, hb⟩ := near_bounds d σ γ hγ
  refine ⟨K, hK, ?_⟩
  have ht0 : ∀ᶠ t in cheapLimit, 0 < t :=
    eventually_cheapLimit_iff.mpr ⟨1, zero_lt_one, fun _ ht _ => ht⟩
  filter_upwards [ht0, hb, near_power_error d hσ hγ hε 0 (by norm_num : (0 : ℝ) < 1)] with
    t ht hbounds hmass
  intro p S hp hS hsub
  let q := discardedProbability σ t p.toNonSignaling
  let R := observationScale t
  let P := rareMassScale σ t
  have hdiscard := ((hbounds p.toNonSignaling hp).budget hp).discarded
  rw [← discardedProbability_eq,
    show (1/4 : ℝ) * observationScale t = observationScale t / 4 by ring] at hdiscard
  have hsource := sourceTracking_le_discardedTracking σ (affineSlope σ t)
    (R/4) p hS hsub
  have hqt : q * t^ε ≤ P := by
    simpa only [pow_zero, mul_one, one_mul] using hmass p.toNonSignaling hp
  have hq : q ≤ P / t^ε := (le_div_iff₀ (Real.rpow_pos_of_pos ht _)).mpr hqt
  have hqt' : t*q ≤ t^(1-ε)*P := by
    calc
      _ ≤ t * (P / t^ε) := mul_le_mul_of_nonneg_left hq ht.le
      _ = _ := by rw [Real.rpow_sub ht, Real.rpow_one]; ring
  refine hsource.trans (hdiscard.trans (ENNReal.ofReal_le_ofReal ?_))
  calc
    K * q * t * R^2 = K * ((t*q)*R^2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hqt' (sq_nonneg _)) hK.le

/-- A uniform bound for the mass of source inputs whose sent signals lie more
than (t^ζ) from the component barycenter. Both the policy and the source
component can vary arbitrarily with the tariff. -/
theorem near_farSource_mass_eventually_le_ae (d : ℕ) {σ γ ρ ζ δ : ℝ}
    (hσ : 1/2 < σ) (hγ : 0 < γ) (hgap : ρ^2 + 2*ζ < 1) (hδ : 0 < δ) (j : ℕ) :
    ∀ᶠ t in cheapLimit,
      ∀ (p : DeterministicPolicy d) (S : Set (Signal d)) (z : Signal d),
        NearGain σ γ t p.toNonSignaling → MeasurableSet S →
        (∀ x ∈ S, observationScale t / 4 < ‖p.sender x - affineSlope σ t • x‖) →
        (∀ᵐ x ∂(sourceLaw d σ).restrict S,
          p.sender x ∈ closedBall z (ρ * observationScale t)) →
        (sourceLaw d σ).real (farSource σ p S (t^ζ)) ≤
          δ * rareMassScale σ t / observationScale t^j := by
  let ε := (1 - (ρ^2 + 2*ζ)) / 2
  have hε : 0 < ε := half_pos (sub_pos.mpr hgap)
  have hgap' : ρ^2 + 2*ζ + ε < 1 := by unfold ε; linarith
  obtain ⟨K, hK, hk⟩ := near_sourceTracking_eventually_le d hσ hγ hε
  have hs := farSource_eventually_mass_le_of_budget d σ hgap' hK.le hδ 2 j
  filter_upwards [hk, hs] with t hcost hmass
  intro p S z hp hS hsub hball
  exact hmass p S z hS hball (hcost p S hp hS hsub)

/-- Pointwise support version on any measurable subset of the discarded source. -/
theorem near_farSource_mass_eventually_le (d : ℕ) {σ γ ρ ζ δ : ℝ}
    (hσ : 1/2 < σ) (hγ : 0 < γ) (hgap : ρ^2 + 2*ζ < 1) (hδ : 0 < δ) (j : ℕ) :
    ∀ᶠ t in cheapLimit,
      ∀ (p : DeterministicPolicy d) (S : Set (Signal d)) (z : Signal d),
        NearGain σ γ t p.toNonSignaling → MeasurableSet S →
        (∀ x ∈ S, observationScale t / 4 < ‖p.sender x - affineSlope σ t • x‖) →
        (∀ x ∈ S, p.sender x ∈ closedBall z (ρ * observationScale t)) →
        (sourceLaw d σ).real (farSource σ p S (t^ζ)) ≤
          δ * rareMassScale σ t / observationScale t^j := by
  filter_upwards [near_farSource_mass_eventually_le_ae d hσ hγ hgap hδ j] with t ht
  intro p S z hp hS hsub hball
  exact ht p S z hp hS hsub ((ae_restrict_iff' hS).2 (ae_of_all _ hball))

end

#print axioms farSource_eventually_mass_le_of_budget
#print axioms near_sourceTracking_eventually_le
#print axioms near_farSource_mass_eventually_le_ae
#print axioms near_farSource_mass_eventually_le

end Journal.UniformScatter
