import Gaussian.Clusters
import ClusterTest.Asymptotic
import Gaussian.RareRate

namespace Journal.Gaussian
open Journal.ClusterTest Threshold Filter MeasureTheory Set
open scoped ENNReal Topology

set_option maxRecDepth 4096
set_option maxHeartbeats 600000

/-- Uniformly over policies, substantial source cells in the retained annulus
fall into at most M groups. The observation test is applied at the physical
scale, not at the radius of the limiting sphere. -/
theorem eventually_classical_clusters (d : ℕ) {σ : ℝ} (hs : 1/2 < σ) :
    ∃ δ > (0 : ℝ), ∀ ε > (0 : ℝ), ε ≤ δ →
      ∀ ρ ξ η K : ℝ, 2 * ρ < ε → 0 < K → (1 - ε / 2 + ρ)^2 + ξ + η < 1 →
        ∀ᶠ t in cheapLimit, ∀ {I : Type} [Fintype I] (p : DeterministicPolicy d)
        (A : I → Set (Signal d)) (x : I → Signal d) (q : ℝ),
          0 ≤ q → q ≤ rareMassScale σ t * t^(-η) →
          (∀ i, MeasurableSet (A i)) →
          (∀ i, ENNReal.ofReal (rareMassScale σ t * t^ξ) ≤ sourceLaw d σ (A i)) →
          (∀ i, |‖x i‖ - signalRadius σ| ≤ δ) →
          (∀ i y, y ∈ A i → dist (p.sender y) (observationScale t • x i) ≤
            ρ * observationScale t) →
          (∀ i j, trackingOn σ p (A i ∪ A j) ≤ ENNReal.ofReal (K*t*q*(observationScale t)^2)) →
          ∃ n ≤ sphericalCodeNumber d (signalRadius σ), ∃ label : I → Fin n,
            Function.Surjective label ∧ ∀ i j, label i = label j ↔ dist (x i) (x j) < ε := by
  obtain ⟨δ,hδ,hc⟩ := gap_cluster_partition d (lt_trans (by norm_num) (signalRadius_gt_two hs))
  refine ⟨δ,hδ,?_⟩
  intro ε hp hε ρ ξ η K hρ hK hgap
  filter_upwards [eventually_no_intermediate_distance d σ hρ hK hgap,
    observationScale_tendsto.eventually (eventually_gt_atTop (0:ℝ))] with t ht hR
  intro I _ p A x q hq hmax hm hmass ha hr htrack
  apply hc ε hp hε x ha
  intro i j
  have htt := ht p (A i) (A j) (observationScale t • x i) (observationScale t • x j)
    (rareMassScale σ t) q (hm i) (hm j) (sourceMass_pos σ hR) hq
      (hr i) (hr j) (le_min (hmass i) (hmass j)) hmax (htrack i j)
  have hh : dist (observationScale t • x i) (observationScale t • x j) =
      dist (x i) (x j) * observationScale t := by
    rw [dist_eq_norm,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos hR,dist_eq_norm,mul_comm]
  rw [hh,mul_lt_mul_iff_of_pos_right hR,mul_lt_mul_iff_of_pos_right hR] at htt
  exact htt.imp_right le_of_lt

#print axioms eventually_classical_clusters
end Journal.Gaussian
