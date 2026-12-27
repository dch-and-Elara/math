import Width.Result
import OddCycle.Equalize
import OddCycle.Main
import Mathlib.Combinatorics.SimpleGraph.CycleGraph

open Filter
open scoped Matrix Topology

namespace Width
universe u

variable {A : Type} [Fintype A]

/-- Finite Lovász duality, in the nonedge-orthogonality convention.
The number on the right is defined separately by the edge-orthogonal supremum. -/
def LovaszDuality (G : SimpleGraph A) : Prop :=
  ∃ (d : ℕ) (v : A → Fin d → ℝ) (h : Fin d → ℝ),
    (∀ a, v a ⬝ᵥ v a = 1) ∧ (h ⬝ᵥ h = 1) ∧
    (∀ a b, a ≠ b → ¬ G.Adj a b → v a ⬝ᵥ v b = 0) ∧
    ∀ a, (graphTheta G)⁻¹ ≤ (h ⬝ᵥ v a)^2

/-- Both quantitative and sequential conclusions for the actual trimmed cuts. -/
def WidthConclusion (G : SimpleGraph A) : Prop :=
  (∀ (δ : ℝ), 0 < δ → ∀ (W : ℕ), 1 ≤ W →
    ∃ C R : ℝ, 0 < C ∧ 0 < R ∧ R < graphTheta G ∧
      ∀ (S : Type u) [Fintype S] (E : Edges A S) (n : ℕ) (s t : S),
      Code (fun a b => a = b ∨ G.Adj a b) E n s t →
      δ * (n+1 : ℝ) ≤ ((narrowCuts E n s t W).card : ℝ) →
      (Fintype.card (AcceptedWord E n s t) : ℝ) ≤ C * R^n) ∧
  ∀ (W : ℕ), 1 ≤ W → ∀ (S : ℕ → Type u) [∀ j, Fintype (S j)]
    (E : ∀ j, Edges A (S j)) (n : ℕ → ℕ) (s t : ∀ j, S j),
    (∀ j, Code (fun a b => a = b ∨ G.Adj a b) (E j) (n j) (s j) (t j)) →
    Tendsto n atTop atTop →
    Tendsto (fun j => (Fintype.card (AcceptedWord (E j) (n j) (s j) (t j)) : ℝ)
      ^ ((n j : ℝ)⁻¹)) atTop (𝓝 (graphTheta G)) →
    Tendsto (fun j => ((narrowCuts (E j) (n j) (s j) (t j) W).card : ℝ) / (n j+1))
      atTop (𝓝 0)

theorem graph_conclusions [Nonempty A] (ts : ThetaGauge.TarskiSeidenberg.{0})
    (G : SimpleGraph A) (dual : LovaszDuality G)
    (hc : ConjugateAbove (graphTheta G)) : WidthConclusion.{u} G := by
  have ht : 0 < graphTheta G := by
    have hh := ThetaGauge.abs_apply_le_W G.Adj (fun i j h => G.ne_of_adj h) (1 : A → ℝ)
      (Classical.choice ‹Nonempty A›)
    rw [ThetaGauge.W_of_nonneg G.Adj (by simp)] at hh
    exact zero_lt_one.trans_le (by simpa [graphTheta] using hh)
  obtain ⟨d,v,h,hv,hh,ho,hw⟩ := dual
  let rep := AlphabetRepresentation.equalize (r := fun a b => a = b ∨ G.Adj a b)
    ht v h hv hh (fun a b h => ho a b (fun e => h (.inl e)) (fun e => h (.inr e))) hw
  exact ⟨fun _ hδ W hW => lovasz_narrow_cut_gap ts G rep hc hδ W hW,
    fun W hW => narrow_cut_density_zero ts rep (fun a => Or.inl rfl) ht hc W hW⟩

theorem odd_cycle_conclusions (ts : ThetaGauge.TarskiSeidenberg.{0})
    (m : ℕ) (hm : 7 ≤ m) (hodd : Odd m)
    (dual : LovaszDuality (SimpleGraph.cycleGraph m))
    (value : graphTheta (SimpleGraph.cycleGraph m) =
      (m : ℝ) * Real.cos (Real.pi / m) / (1 + Real.cos (Real.pi / m))) :
    WidthConclusion.{u} (SimpleGraph.cycleGraph m) := by
  let : NeZero m := ⟨by omega⟩
  apply graph_conclusions ts _ dual
  rw [value]
  exact OddCycle.conjugateAbove hm hodd

#print axioms graph_conclusions
#print axioms odd_cycle_conclusions
end Width
