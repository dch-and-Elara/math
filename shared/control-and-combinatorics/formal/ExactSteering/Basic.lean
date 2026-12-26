import Gaussian.GaussianModel
import Mathlib.Analysis.Matrix.Order

namespace Journal.ExactSteering

open Journal.Gaussian
open scoped BigOperators MatrixOrder ComplexOrder

/-- Exact steering bound for finite unit directions, with conflicts at distance
strictly below D. The reference matrix may have zero trace. -/
def ExactBound (d : ℕ) (D U : ℝ) : Prop :=
  ∀ {I n : Type*} [Fintype I] [Fintype n] [DecidableEq n]
    (e : I → Signal d) (ρ : Matrix n n ℂ) (τ : I → Matrix n n ℂ),
      (∀ i, ‖e i‖ = 1) →
      ρ.PosSemidef →
      (∀ i, (τ i).PosSemidef) →
      (∀ i, τ i ≤ ρ) →
      (∀ i j, i ≠ j → dist (e i) (e j) < D → τ i * τ j = 0) →
      (∑ i, (τ i).trace.re) ≤ U * ρ.trace.re

end Journal.ExactSteering
