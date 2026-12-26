import Planar.ArcBound
import Planar.MatrixRepair
import Planar.Angles

namespace Journal.Planar

open Matrix Journal.KernelBound Journal.Shorting Filter
open scoped BigOperators MatrixOrder Matrix.Norms.L2Operator ComplexOrder Topology

variable {I n : Type*} [Fintype I] [DecidableEq I] [Fintype n] [DecidableEq n]

/-- The finite §8 bound, with the explicit repair error and no dimension-dependent factor. -/
theorem finite_arc_steering_bound {L d : ℝ} (hd : 0 < d) (hdL : d ≤ L)
    (a : I → ℝ) (ha₀ : ∀ i, 0 ≤ a i) (haL : ∀ i, a i < L)
    (ρ : Mat n) (τ : I → Mat n) (hρ : ρ.PosSemidef)
    (hτ : ∀ i, (τ i).PosSemidef) (hdom : ∀ i, τ i ≤ ρ) {κ : ℝ} (hκ : 0 < κ) :
    steeringMass τ ≤ (⌊L / d⌋₊ : ℝ) *
      ((1 + κ) * ρ.trace.re + (1 + κ⁻¹) * repairError (fun i j => arcConflict L d (a i) (a j)) τ) := by
  let conflict := fun i j => arcConflict L d (a i) (a j)
  obtain ⟨ρ', τ', hρ', hτ', horth, hcost⟩ :=
    finite_matrix_repair conflict (fun _ _ => arcConflict_symm) ρ τ hρ hτ hdom hκ
  rw [← hcost]
  exact (Finset.sum_le_sum (fun i _ => (hτ' i).2.2)).trans
    (exact_arc_mass hd hdL a ha₀ haL ρ' τ' hρ' (fun i => (hτ' i).1) (fun i => (hτ' i).2.1) horth)

/-- The same bound on unit vectors in the plane, using the angle from the
kernel and Gaussian converse modules as the conflict test. -/
theorem finite_planar_steering_bound {θ : ℝ} (hθ : 0 < θ) (hθπ : θ ≤ Real.pi)
    (direction : I → EuclideanSpace ℝ (Fin 2)) (hunit : ∀ i, ‖direction i‖ = 1)
    (ρ : Mat n) (τ : I → Mat n) (hρ : ρ.PosSemidef)
    (hτ : ∀ i, (τ i).PosSemidef) (hdom : ∀ i, τ i ≤ ρ) {κ : ℝ} (hκ : 0 < κ) :
    steeringMass τ ≤ (⌊Real.pi / θ⌋₊ : ℝ) *
      ((1 + κ) * ρ.trace.re + (1 + κ⁻¹) *
        repairError (fun i j => InnerProductGeometry.angle (direction i) (direction j) < 2 * θ) τ) := by
  classical
  choose a ha₀ haL he using fun i => polarDirection_surj_unit (direction i) (hunit i)
  have hrel : (fun i j => arcConflict (2 * Real.pi) (2 * θ) (a i) (a j)) =
      (fun i j => InnerProductGeometry.angle (direction i) (direction j) < 2 * θ) := by
    funext i j
    apply propext
    rw [angular_conflict_iff (ha₀ i) (haL i) (ha₀ j) (haL j), he i, he j]
  have h := finite_arc_steering_bound (L := 2 * Real.pi) (d := 2 * θ)
    (by linarith) (by linarith) a ha₀ haL ρ τ hρ hτ hdom hκ
  rw [hrel, mul_div_mul_left Real.pi θ (by norm_num : (2 : ℝ) ≠ 0)] at h
  exact h

section Asymptotic

variable {X : Type*} {l : Filter X}
variable {ι h : X → Type*} [∀ x, Fintype (ι x)] [∀ x, DecidableEq (ι x)]
variable [∀ x, Fintype (h x)] [∀ x, DecidableEq (h x)]

/-- Uniformity in the receiver dimension and number of sectors, as needed for
the tariff limit. The reference and the ordered trace-norm error are explicit. -/
theorem eventually_planar_steering_bound {θ : ℝ} (hθ : 0 < θ) (hθπ : θ ≤ Real.pi)
    (direction : ∀ x, ι x → EuclideanSpace ℝ (Fin 2)) (hunit : ∀ x i, ‖direction x i‖ = 1)
    (ρ : ∀ x, Mat (h x)) (τ : ∀ x, ι x → Mat (h x))
    (hρ : ∀ x, (ρ x).PosSemidef) (hτ : ∀ x i, (τ x i).PosSemidef)
    (hdom : ∀ x i, τ x i ≤ ρ x)
    (htrace : Tendsto (fun x => (ρ x).trace.re) l (𝓝 1))
    (herror : Tendsto (fun x => repairError
      (fun i j => InnerProductGeometry.angle (direction x i) (direction x j) < 2 * θ)
      (τ x)) l (𝓝 0)) :
    ∀ δ > (0 : ℝ), ∀ᶠ x in l, steeringMass (τ x) < (⌊Real.pi / θ⌋₊ : ℝ) + δ := by
  intro δ hδ
  let r : ℝ := ⌊Real.pi / θ⌋₊
  have hr : 0 ≤ r := Nat.cast_nonneg _
  let κ := δ / (2 * (r + 1))
  have hd : 0 < 2 * (r + 1) := by positivity
  have hκ : 0 < κ := div_pos hδ hd
  have hk : κ * (2 * (r + 1)) = δ := div_mul_cancel₀ _ hd.ne'
  have hb : r * (1 + κ) < r + δ := by nlinarith
  let error x := repairError
    (fun i j => InnerProductGeometry.angle (direction x i) (direction x j) < 2 * θ) (τ x)
  have ht : Tendsto (fun x => r * ((1 + κ) * (ρ x).trace.re + (1 + κ⁻¹) * error x))
      l (𝓝 (r * (1 + κ))) := by
    simpa only [mul_one, mul_zero, add_zero] using
      ((htrace.const_mul (1 + κ)).add (herror.const_mul (1 + κ⁻¹))).const_mul r
  filter_upwards [ht.eventually_lt_const hb] with x hx
  exact lt_of_le_of_lt
    (finite_planar_steering_bound hθ hθπ (direction x) (hunit x) (ρ x) (τ x)
      (hρ x) (hτ x) (hdom x) hκ) hx

end Asymptotic

#print axioms Journal.Planar.finite_planar_steering_bound
#print axioms Journal.Planar.eventually_planar_steering_bound

end Journal.Planar
