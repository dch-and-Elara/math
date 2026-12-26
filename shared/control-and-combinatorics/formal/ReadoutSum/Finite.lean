import TotalEffort.Finite

namespace Journal.ReadoutSum

open Journal.Gaussian Journal.Coarse Journal.SectorEffort Journal.ActiveBins Journal.TotalEffort
  MeasureTheory Set
open scoped BigOperators

noncomputable section

variable {d n : ℕ} {s ρ σ η ε t ζ : ℝ}

/-- The active-bin tracking integrals of one fine cell are charged to that
cell's original tracking integral under the actual law. -/
theorem sum_binEvent_tracking_le (p : NonSignalingPolicy d)
    (F : FineSectors d s ρ σ η ε t ζ) (κ : ℝ) (ht : 0 < t)
    (hm : FiniteActionMoments σ p) (i : F.Index) :
    (∑ j, ∫ q in binEvent F κ i j, ‖q.2.1 - q.2.2‖ ^ 2 ∂actualLaw σ p) ≤
      ∫ q in F.event i, ‖q.2.1 - q.2.2‖ ^ 2 ∂actualLaw σ p := by
  have hi : Integrable (fun q => ‖q.2.1 - q.2.2‖ ^ 2) (actualLaw σ p) :=
    (((actual_memLp_outputs σ p hm).1.sub
      (actual_memLp_outputs σ p hm).2).integrable_norm_pow (by decide : 2 ≠ 0))
  rw [← integral_iUnion_fintype (binEvent_measurable F κ i) (binEvent_disjoint F κ i ht)
    (fun _ => hi.integrableOn)]
  have hsub : (⋃ j, binEvent F κ i j) ⊆ F.event i := iUnion_subset fun _ => inter_subset_left
  exact setIntegral_mono_set hi.integrableOn (ae_of_all _ fun _ => sq_nonneg _)
    (Filter.Eventually.of_forall fun _ hq => hsub hq)

/-- Sum per-bin estimates with a common likelihood coefficient and an error
per unit of retained mass. -/
theorem sum_bin_estimates_le (p : FiniteQuantumPolicy d n)
    (F : FineSectors d s ρ σ η ε t ζ) (κ : ℝ) (ht : 0 < t) (hP : 0 < rareMassScale σ t)
    (hm : FiniteActionMoments σ p.toNonSignaling)
    (a : (i : F.Index) → ActiveIndex F κ i → ℝ) {ℓ D : ℝ} (hD : 0 ≤ D)
    (hrow : ∀ i j, ℓ * a i j ≤
      (∫ q in binEvent F κ i j, ‖q.2.1 - q.2.2‖ ^ 2 ∂actualLaw σ p.toNonSignaling) +
        D * (binProbability F κ i j * (rowState p F κ i j).trace.re)) :
    ℓ * (∑ i, ∑ j, a i j) ≤
      (∑ i, ∫ q in F.event i, ‖q.2.1 - q.2.2‖ ^ 2 ∂actualLaw σ p.toNonSignaling) +
        D * discardedProbability σ t p.toNonSignaling := by
  have hrows := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
    Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hrow i j
  simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hrows
  exact hrows.trans (add_le_add
    (Finset.sum_le_sum fun i _ => sum_binEvent_tracking_le p.toNonSignaling F κ ht hm i)
    (mul_le_mul_of_nonneg_left (sum_binProbability_mul_trace_le_discarded p F κ ht hP) hD))

end

end Journal.ReadoutSum
