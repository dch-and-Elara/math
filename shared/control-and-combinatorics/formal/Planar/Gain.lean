import Planar.Upper
import Planar.Code
import Gaussian.QuantumLimit

namespace Journal.Planar

open Matrix Journal.KernelBound Journal.Shorting Journal.Gaussian Filter
open scoped BigOperators MatrixOrder Matrix.Norms.L2Operator ComplexOrder Topology

section Matrix

variable {I n : Type*} [Fintype I] [DecidableEq I] [Fintype n] [DecidableEq n]

/-- The caps from §7.2 enter the planar estimate through shorting monotonicity. -/
theorem finite_planar_steering_bound_of_shorted {θ : ℝ} (hθ : 0 < θ) (hθπ : θ ≤ Real.pi)
    (direction : I → EuclideanSpace ℝ (Fin 2)) (hunit : ∀ i, ‖direction i‖ = 1)
    (ρ : Mat n) (τ : I → Mat n) (hρ : ρ.PosSemidef)
    (S : I → Submodule ℂ (Space n)) (hτ : ∀ i, (τ i).PosSemidef)
    (hcaps : ∀ i, τ i ≼ shorted ρ hρ (S i)) {κ : ℝ} (hκ : 0 < κ) :
    steeringMass τ ≤ (⌊Real.pi / θ⌋₊ : ℝ) *
      ((1 + κ) * ρ.trace.re + (1 + κ⁻¹) *
        repairError (fun i j => InnerProductGeometry.angle (direction i) (direction j) < 2 * θ) τ) :=
  finite_planar_steering_bound hθ hθπ direction hunit ρ τ hρ hτ
    (fun i => loewner_trans (hcaps i) (shorted_le ρ hρ (S i))) hκ

end Matrix

section Radius

variable {X : Type*} {l : Filter X}
variable {ι h : X → Type*} [∀ x, Fintype (ι x)] [∀ x, DecidableEq (ι x)]
variable [∀ x, Fintype (h x)] [∀ x, DecidableEq (h x)]

/-- Choose a strict angular cutoff with the same packing number at the physical
radius. This is the uniform steering bound replacing the cap kernel ratio. -/
theorem eventually_planar_steering_at_radius {a : ℝ} (ha : 1 < a)
    (direction : ∀ x, ι x → EuclideanSpace ℝ (Fin 2)) (hunit : ∀ x i, ‖direction x i‖ = 1)
    (ρ : ∀ x, Mat (h x)) (τ : ∀ x, ι x → Mat (h x))
    (hρ : ∀ x, (ρ x).PosSemidef) (hτ : ∀ x i, (τ x i).PosSemidef)
    (hdom : ∀ x i, τ x i ≤ ρ x)
    (htrace : Tendsto (fun x => (ρ x).trace.re) l (𝓝 1))
    (herror : ∀ θ : ℝ, 0 < θ → θ < Real.arcsin (1 / a) →
      Tendsto (fun x => repairError
        (fun i j => InnerProductGeometry.angle (direction x i) (direction x j) < 2 * θ)
        (τ x)) l (𝓝 0)) :
    ∀ δ > (0 : ℝ), ∀ᶠ x in l, steeringMass (τ x) < (sphericalCodeNumber 2 a : ℝ) + δ := by
  have ha₀ : 0 < a := by linarith
  have hθ₀ : 0 < Real.arcsin (1 / a) := Real.arcsin_pos.mpr (div_pos zero_lt_one ha₀)
  obtain ⟨θ, hθ, hlt, hfloor⟩ := exists_smaller_same_floor hθ₀
  have hθπ : θ ≤ Real.pi := by linarith [Real.arcsin_le_pi_div_two (1 / a), Real.pi_pos]
  rw [planar_sphericalCodeNumber ha, ← hfloor]
  exact eventually_planar_steering_bound hθ hθπ direction hunit ρ τ hρ hτ hdom htrace
    (herror θ hθ hlt)

end Radius

/-- Propagate the steering estimate through the scalar allocation, once its
model-level comparison and vanishing error have been supplied. -/
theorem gainUpper_of_planar_allocation {L : Filter ℝ} {gain mass err : ℝ → ℝ}
    {q r : ℝ} (hq : 0 ≤ q) (hm : GainUpper L mass r)
    (he : Tendsto err L (𝓝 0)) (ha : ∀ᶠ t in L, gain t ≤ q * mass t + err t) :
    GainUpper L gain (q * r) := by
  intro b hb
  let δ := (b - q * r) / (2 * (q + 1))
  have hd : 0 < 2 * (q + 1) := by positivity
  have hδ : 0 < δ := div_pos (sub_pos.mpr hb) hd
  have hprod : δ * (2 * (q + 1)) = b - q * r := div_mul_cancel₀ _ hd.ne'
  filter_upwards [hm (r + δ) (by linarith), he.eventually_lt_const hδ, ha] with t hmt het hat
  have hmul := mul_le_mul_of_nonneg_left hmt.le hq
  nlinarith only [hmul, het, hat, hprod, mul_nonneg hq hδ.le, hδ]

/-- Take the tariff limit before removing the core loss. The hypothesis is the
pointwise cost allocation of §7.4–7.5 for each fixed core loss. -/
theorem planar_gainUpper_remove_core_loss {gain : ℝ → ℝ} {η r : ℝ}
    (halloc : ∀ᶠ Δ in cheapLimit, ∃ (mass err : ℝ → ℝ),
      GainUpper cheapLimit mass r ∧ Tendsto err cheapLimit (𝓝 0) ∧
      (∀ᶠ t in cheapLimit, gain t ≤ quantumAveragingFactor η Δ * mass t + err t)) :
    GainUpper cheapLimit gain r := by
  apply quantum_upper_remove_core_loss (η := η)
  filter_upwards [halloc] with Δ hΔ
  obtain ⟨mass, err, hm, he, ha⟩ := hΔ
  exact gainUpper_of_planar_allocation (Real.exp_pos _).le hm he ha

#print axioms Journal.Planar.finite_planar_steering_bound_of_shorted
#print axioms Journal.Planar.eventually_planar_steering_at_radius
#print axioms Journal.Planar.gainUpper_of_planar_allocation
#print axioms Journal.Planar.planar_gainUpper_remove_core_loss

end Journal.Planar
