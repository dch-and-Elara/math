import GuardGrowth.Matrices
import OddCycle.Main
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Analysis.Normed.Algebra.Spectrum

namespace Width.GuardGrowth

open Polynomial
open scoped Matrix ENNReal

variable {I : Type*} [Fintype I] [DecidableEq I]

noncomputable def complexMatrix (P : Matrix I I ℕ) : Matrix I I ℂ :=
  P.map (Nat.castRingHom ℂ)

/-- The part of Perron–Frobenius used here. A nonnegative finite matrix has
its real spectral radius as an eigenvalue. The numerical radius is stated
via an upper bound and an attaining eigenvalue of the complex matrix. -/
def PerronFrobenius (I : Type*) [Fintype I] [DecidableEq I] : Prop :=
  ∀ (P : Matrix I I ℕ) (ρ : ℝ), 0 ≤ ρ →
    (∀ z ∈ spectrum ℂ (complexMatrix P), ‖z‖ ≤ ρ) →
    (∃ z ∈ spectrum ℂ (complexMatrix P), ‖z‖ = ρ) →
    (ρ : ℂ) ∈ spectrum ℂ (complexMatrix P)

private theorem complex_charpoly (P : Matrix I I ℕ) :
    ((P.map (Nat.castRingHom ℤ)).charpoly).map (Int.castRingHom ℂ) =
      (complexMatrix P).charpoly := by
  rw [← Matrix.charpoly_map]
  congr 1

/-- An integer characteristic polynomial transports the eigenvalue
`τ^n` to the larger eigenvalue `z^n`. -/
theorem larger_eigenvalue {τ : ℝ} (hτ : 0 < τ) (hc : ConjugateAbove τ)
    (P : Matrix I I ℕ) {n : ℕ} (hn : 0 < n)
    (heig : ((τ^n : ℝ) : ℂ) ∈ spectrum ℂ (complexMatrix P)) :
    ∃ z ∈ spectrum ℂ (complexMatrix P), τ^n < ‖z‖ := by
  obtain ⟨z,hz,hpoly⟩ := hc
  let p := (P.map (Nat.castRingHom ℤ)).charpoly
  have hpC : p.eval₂ (Int.castRingHom ℂ) ((τ^n : ℝ) : ℂ) = 0 := by
    rw [eval₂_eq_eval_map, complex_charpoly]
    exact (Matrix.mem_spectrum_iff_isRoot_charpoly.mp heig)
  have hpR : p.eval₂ (Int.castRingHom ℝ) (τ^n) = 0 := by
    apply Complex.ofRealHom.injective
    rw [OddCycle.map_eval_int, map_zero]
    exact hpC
  have hq : (p.comp (X^n)).eval₂ (Int.castRingHom ℝ) τ = 0 := by
    simpa [Polynomial.eval₂_comp] using hpR
  have hzC : p.eval₂ (Int.castRingHom ℂ) (z^n) = 0 := by
    simpa [Polynomial.eval₂_comp] using hpoly _ hq
  refine ⟨z^n, Matrix.mem_spectrum_iff_isRoot_charpoly.mpr ?_, ?_⟩
  · rw [IsRoot.def, ← complex_charpoly, ← eval₂_eq_eval_map]
    exact hzC
  · simpa only [norm_pow] using pow_lt_pow_left₀ hz hτ.le hn.ne'

theorem periodic_radius_ne {τ : ℝ} (PF : PerronFrobenius I) (hτ : 0 < τ)
    (hc : ConjugateAbove τ) (P : Matrix I I ℕ) {n : ℕ} (hn : 0 < n)
    (hbound : ∀ z ∈ spectrum ℂ (complexMatrix P), ‖z‖ ≤ τ^n) :
    ¬ ∃ z ∈ spectrum ℂ (complexMatrix P), ‖z‖ = τ^n := by
  intro hmax
  obtain ⟨z,hz,hl⟩ := larger_eigenvalue hτ hc P hn
    (PF P (τ^n) (pow_nonneg hτ.le _) hbound hmax)
  exact hl.not_ge (hbound z hz)

theorem oddCycle_periodic_radius_ne (PF : PerronFrobenius I) {m : ℕ} (hm : 7 ≤ m)
    (hodd : Odd m) (P : Matrix I I ℕ) {n : ℕ} (hn : 0 < n)
    (hbound : ∀ z ∈ spectrum ℂ (complexMatrix P), ‖z‖ ≤ (OddCycle.tau m)^n) :
    ¬ ∃ z ∈ spectrum ℂ (complexMatrix P), ‖z‖ = (OddCycle.tau m)^n :=
  periodic_radius_ne PF (OddCycle.tau_pos hm) (OddCycle.conjugateAbove hm hodd) P hn hbound

#print axioms larger_eigenvalue
#print axioms oddCycle_periodic_radius_ne

end Width.GuardGrowth
