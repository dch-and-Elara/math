
import Gaussian.SphericalCode
import Mathlib.Order.ConditionallyCompleteLattice.Finset

namespace Journal.Gaussian

open Set

/-- Compactness gives a finite ceiling on cardinalities at each strictly
positive separation. Open balls of radius sep/2 can contain at most one point. -/
theorem compact_closedCode_cardinality_bound {E : Type*} [MetricSpace E] {S : Set E}
    (hS : IsCompact S) {sep : ℝ} (hsep : 0 < sep) :
    ∃ N : ℕ, ∀ {n : ℕ} {f : Fin n → E}, ClosedCode S sep f → n ≤ N := by
  classical
  obtain ⟨centers, _, hfinite, hcover⟩ := hS.finite_cover_balls (half_pos hsep)
  let _ : Fintype centers := hfinite.fintype
  refine ⟨Fintype.card centers, fun {n f} hf => ?_⟩
  have hnear (i : Fin n) : ∃ p : centers, dist (f i) p.1 < sep / 2 := by
    obtain ⟨y, hy⟩ := Set.mem_iUnion.mp (hcover (hf.1 i))
    obtain ⟨hyc, hyball⟩ := Set.mem_iUnion.mp hy
    exact ⟨⟨y, hyc⟩, hyball⟩
  choose p hp using hnear
  have hp_injective : Function.Injective p := by
    intro i j hpij
    by_contra hij
    have hi := hp i
    have hj := hp j
    rw [hpij] at hi
    have htriangle := dist_triangle_right (f i) (f j) (p j).1
    linarith [hf.2 hij]
  simpa using Fintype.card_le_of_injective p hp_injective

/-- The number of vertices in a largest closed code on a given set. -/
noncomputable def closedCodeNumber {E : Type*} [MetricSpace E] (S : Set E) (sep : ℝ) : ℕ :=
  sSup {n : ℕ | ∃ f : Fin n → E, ClosedCode S sep f}

/-- The supremum is finite and attained in the setting used for r2 Theorem A. -/
theorem closedCodeNumber_spec {E : Type*} [MetricSpace E] {S : Set E} (hS : IsCompact S)
    {sep : ℝ} (hsep : 0 < sep) :
    (∃ f : Fin (closedCodeNumber S sep) → E, ClosedCode S sep f) ∧
    (∀ {n : ℕ} {f : Fin n → E}, ClosedCode S sep f → n ≤ closedCodeNumber S sep) := by
  obtain ⟨N, hN⟩ := compact_closedCode_cardinality_bound hS hsep
  let sizes : Set ℕ := {n : ℕ | ∃ f : Fin n → E, ClosedCode S sep f}
  have hne : sizes.Nonempty := ⟨0, Fin.elim0, fun i => Fin.elim0 i, by intro i; exact Fin.elim0 i⟩
  have hbounded : BddAbove sizes := ⟨N, by rintro n ⟨f, hf⟩; exact hN hf⟩
  have hfinite : sizes.Finite := (Set.finite_Iic N).subset (by rintro n ⟨f, hf⟩; exact hN hf)
  change (∃ f : Fin (sSup sizes) → E, ClosedCode S sep f) ∧
    (∀ {n : ℕ} {f : Fin n → E}, ClosedCode S sep f → n ≤ sSup sizes)
  exact ⟨hne.csSup_mem hfinite, fun {n f} hf => le_csSup hbounded ⟨f, hf⟩⟩

/-- The spherical code count in r2, at the physical plateau radius a. -/
noncomputable def sphericalCodeNumber (d : ℕ) (a : ℝ) : ℕ :=
  closedCodeNumber (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) a) 2

theorem sphericalCodeNumber_spec (d : ℕ) (a : ℝ) :
    (∃ f : Fin (sphericalCodeNumber d a) → EuclideanSpace ℝ (Fin d),
      ClosedCode (Metric.sphere 0 a) 2 f) ∧
    (∀ {n : ℕ} {f : Fin n → EuclideanSpace ℝ (Fin d)},
      ClosedCode (Metric.sphere 0 a) 2 f → n ≤ sphericalCodeNumber d a) :=
  closedCodeNumber_spec (isCompact_sphere 0 a) (by norm_num)

#print axioms compact_closedCode_cardinality_bound
#print axioms sphericalCodeNumber_spec

end Journal.Gaussian
