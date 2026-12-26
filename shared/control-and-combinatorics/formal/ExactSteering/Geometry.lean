import ExactSteering.Basic
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

namespace Journal.ExactSteering

open Journal.Gaussian
open scoped InnerProductSpace

/-- A strict angular conflict implies a strict chord conflict at the corresponding cutoff. -/
theorem dist_lt_chord_of_angle_lt {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) {θ : ℝ}
    (hθ : 0 < θ) (hθπ : θ ≤ Real.pi / 2)
    (hangle : InnerProductGeometry.angle u v < 2 * θ) :
    dist u v < 2 * Real.sin θ := by
  let α := InnerProductGeometry.angle u v
  have hα : α ∈ Set.Icc 0 Real.pi :=
    ⟨InnerProductGeometry.angle_nonneg _ _, InnerProductGeometry.angle_le_pi _ _⟩
  have h2θ : 2 * θ ∈ Set.Icc 0 Real.pi := ⟨by linarith only [hθ], by linarith only [hθπ]⟩
  have hcos : Real.cos (2 * θ) < Real.cos α := Real.strictAntiOn_cos hα h2θ hangle
  have hinner : Real.cos α = ⟪u, v⟫_ℝ := by
    change Real.cos (InnerProductGeometry.angle u v) = _
    rw [InnerProductGeometry.cos_angle, hu, hv, mul_one, div_one]
  have hsq : (dist u v) ^ 2 = 2 - 2 * Real.cos α := by
    rw [dist_eq_norm, norm_sub_sq_real, hu, hv, hinner]
    ring
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ (by linarith [Real.pi_pos])
  apply (sq_lt_sq₀ dist_nonneg (by positivity : 0 ≤ 2 * Real.sin θ)).mp
  rw [hsq, Real.cos_two_mul'] at *
  nlinarith only [hcos, Real.sin_sq_add_cos_sq θ]

/-- A cutoff strictly below the reference angle gives a physical chord
strictly less than two at radius a. -/
theorem chord_cutoff {a θ : ℝ} (ha : 1 < a) (hθ : 0 < θ)
    (hθa : θ < Real.arcsin (1 / a)) :
    0 < 2 * Real.sin θ ∧ a * (2 * Real.sin θ) < 2 := by
  have ha₀ : 0 < a := by linarith only [ha]
  have harg₀ : 0 ≤ (1 : ℝ) / a := div_nonneg zero_le_one ha₀.le
  have harg₁ : (1 : ℝ) / a ≤ 1 := (div_le_iff₀ ha₀).mpr (by simpa using ha.le)
  have href := Real.arcsin_le_pi_div_two (1 / a)
  have hsin := Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos]) href hθa
  rw [Real.sin_arcsin (by linarith only [harg₀]) harg₁] at hsin
  refine ⟨mul_pos (by norm_num) (Real.sin_pos_of_pos_of_lt_pi hθ (by linarith [Real.pi_pos])),
    ?_⟩
  have h := mul_lt_mul_of_pos_left hsin ha₀
  rw [mul_div_cancel₀ _ ha₀.ne'] at h
  nlinarith only [h]

end Journal.ExactSteering
