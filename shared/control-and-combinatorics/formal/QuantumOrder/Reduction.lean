import QuantumOrder.Integral

namespace Journal.QuantumOrder
open Matrix Journal.Shorting Journal.KernelBound Journal.Testing Journal.Gaussian Journal.Window
open MeasureTheory
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ENNReal
noncomputable section
variable {d : ℕ} {ι n : Type*} [Fintype ι] [Fintype n] [DecidableEq n]

theorem order_for_weights (b : ι → ℝ) : ∃ _ : LinearOrder ι, Antitone b := by
  let f : ι → Lex (ℝ × Fin (Fintype.card ι)) := fun i => toLex (-b i,Fintype.equivFin ι i)
  have hf : Function.Injective f := by
    intro i j h
    exact (Fintype.equivFin ι).injective (congrArg (fun a => (ofLex a).2) h)
  refine ⟨LinearOrder.lift' f hf, ?_⟩
  intro i j hij
  change f i ≤ f j at hij
  rcases Prod.Lex.le_iff.mp hij with h | ⟨h,_⟩
  · exact le_of_lt (neg_lt_neg_iff.mp h)
  · exact (neg_injective h).ge

/-- Produces an integrable lower bound independent of the receiver observable.
Only ordinary deterministic subsets of the finite input partition are needed. -/
theorem reduce_matrix (c : Signal d) (H : ℝ) (W : Set (Signal d))
    (p E : ι → ℝ) (hp : ∀ i, 0 ≤ p i) {C β : ℝ} (hc : 0 ≤ C)
    (hs : ∀ S : Finset ι, ∑ i ∈ S, E i - β * integralRate c H W (∑ i ∈ S, p i) ≤ C)
    (T : Mat n) (hT : T.PosSemidef) (B : ι → Mat n)
    (hB : ∀ i, (B i).PosSemidef) (hle : ∀ i, B i ≼ T) :
    ∃ L : Signal d → ℝ, IntegrableOn L W ∧ (∀ z, 0 ≤ L z) ∧
      (∀ z, ∀ F : Mat n, F.IsHermitian →
        L z ≤ (noiseLikelihood z).toReal * tracePair T (F*F) +
          (noiseLikelihood (z-c)).toReal *
            tracePair (weightedRows p B) ((F-H • 1)*(F-H • 1))) ∧
      ∑ i, (B i).trace.re * E i - β * (∫ z in W, L z) ≤ T.trace.re * C := by
  let b i := (B i).trace.re
  obtain ⟨o,ho⟩ := order_for_weights b
  let _ : LinearOrder ι := o
  have ht : 0 ≤ T.trace.re := (Complex.nonneg_iff.mp hT.trace_nonneg).1
  have hb (i : ι) : 0 ≤ b i := (Complex.nonneg_iff.mp (hB i).trace_nonneg).1
  have hb' (i : ι) : b i ≤ T.trace.re := by
    have hh : 0 ≤ (T-B i).trace.re :=
      (Complex.nonneg_iff.mp (Matrix.PosSemidef.trace_nonneg (hle i))).1
    rwa [Matrix.trace_sub, Complex.sub_re, sub_nonneg] at hh
  exact ⟨orderedLoss c H p b, (orderedLoss_integral c H p b hp W).1,
    orderedLoss_nonneg c H p b hp hb,
    fun z => matrix_cost p hp (noise_positive z) (noise_positive (z-c)).le H T hT B hB hle,
    ordered_comparison c H W p b E hp ht hc hb hb' ho hs⟩

#print axioms reduce_matrix
end
end Journal.QuantumOrder
