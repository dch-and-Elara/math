import Affine.Counterexample
import Affine.SpectralMoment

open scoped BigOperators
open Finset Matrix

namespace Affine

set_option linter.unusedSectionVars false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem moments_of_noise {f g : Cube ι → ℝ}
    (he : (𝔼 x, f x ^ 2) = 𝔼 x, g x ^ 2)
    (hn : ∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ 1 → noise ρ g ≤ noise ρ f)
    {p : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1) : moment p f ≤ moment p g := by
  apply Spectral.moments_of_noise (fun S : Finset ι => S.card) _ hn hp₀ hp₁
  rw [← parseval, ← parseval, he]

/-- The full positive range of manuscript 2246, Theorem 1(ii). -/
theorem moment_comparison (L : Matrix ι ι Bit) (b : Cube ι) (hL : L.det ≠ 0)
    (f : Cube ι → ℝ) (hf : IsIncreasing f) {p : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1) :
    moment p f ≤ moment p (f ∘ affine L b) :=
  moments_of_noise (Fintype.expect_equiv (affineEquiv L b hL).symm _ _
      (fun x => by change f x ^ 2 = f ((affineEquiv L b hL) ((affineEquiv L b hL).symm x)) ^ 2
                   rw [Equiv.apply_symm_apply]))
    (noise_comparison L b hL f hf) hp₀ hp₁

theorem binary_moment_threshold {p : ℝ} (hp : 0 < p) :
    (∀ (n : ℕ) (L : Matrix (Fin n) (Fin n) Bit) (b : Cube (Fin n)) (f : Cube (Fin n) → ℝ),
      L.det ≠ 0 → IsIncreasing f → moment p f ≤ moment p (f ∘ affine L b)) ↔ p ≤ 1 := by
  constructor
  · intro h
    by_contra! h'
    have hbad := (three_bit_high_moment_counterexample h').2.2.2
    exact hbad.not_ge (h 3 majorityMatrix 0 majority3 majorityMatrix_det majority3_increasing)
  · exact fun h n L b f hL hf => moment_comparison L b hL f hf hp h

#print axioms moment_comparison
#print axioms binary_moment_threshold

end Affine






