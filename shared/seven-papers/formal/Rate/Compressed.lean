import Rate.Gap
import Width.NearStationary

namespace Rate
open Width Filter
open scoped Topology BigOperators Matrix

variable {I : Type} [Fintype I] [DecidableEq I]

theorem compressed_gap (q : ℕ) {τ δ : ℝ} (hτ : 0 < τ) (hc : ConjugateAbove τ)
    (hδ : 0 < δ) (G : ConeGauge I) (tests : Finset (MvPolynomial I ℝ))
    (hdesc : ∀ u ∈ G.unit, ∀ y,
      (∀ p ∈ tests, (MvPolynomial.eval y p = 0 ↔ MvPolynomial.eval u p = 0) ∧
        (0 < MvPolynomial.eval y p ↔ 0 < MvPolynomial.eval u p)) → y ∈ G.unit) :
    ∃ C R : ℝ, 0 < C ∧ 0 < R ∧ R < τ ∧
      ∀ r : CompressedRun q τ G δ, r.cardinality ≤ C * R ^ r.length := by
  refine exp_gap hτ (fun r : CompressedRun q τ G δ => r.length)
    (fun r => r.cardinality) ?_ ?_
  · intro r
    have hp : 0 < r.cardinality := r.finish ▸ r.state_positive r.count
    have h : 0 ≤ (r.length:ℝ) * Real.log τ - Real.log r.cardinality :=
      (Finset.sum_nonneg fun j hj =>
        sub_nonneg.mpr (r.factor_le_one hτ j (Finset.mem_range.mp hj))).trans (r.loss_bound hτ)
    rw [← Real.log_pow] at h
    exact (Real.log_le_log_iff hp (pow_pos hτ _)).mp (sub_nonneg.mp h)
  · intro r _ hn hlim hlog
    exact compressed_no_near_rate hτ hc hδ G tests hdesc r hn hlim hlog

#print axioms compressed_gap
end Rate
