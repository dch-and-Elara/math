import ExactSteering.Geometry
import Planar.ArcBound
import Planar.Code

namespace Journal.ExactSteering

open Journal.Gaussian Journal.Planar
open scoped BigOperators MatrixOrder ComplexOrder

/-- The planar exact steering coefficient with a strict chord margin. -/
theorem planar_exactBound {a : ℝ} (ha : 1 < a) :
    ∃ D > (0 : ℝ), a * D < 2 ∧ ExactBound 2 D (sphericalCodeNumber 2 a : ℝ) := by
  let θ₀ := Real.arcsin (1 / a)
  have ha₀ : 0 < a := by linarith only [ha]
  have hθ₀ : 0 < θ₀ := Real.arcsin_pos.mpr (div_pos one_pos ha₀)
  obtain ⟨θ, hθ, hlt, hfloor⟩ := exists_smaller_same_floor hθ₀
  have hθπ : θ ≤ Real.pi / 2 := hlt.le.trans (Real.arcsin_le_pi_div_two _)
  obtain ⟨hD, hmargin⟩ := chord_cutoff ha hθ hlt
  refine ⟨2 * Real.sin θ, hD, hmargin, ?_⟩
  classical
  intro I n _ _ _ e ρ τ he hρ hτ hdom horth
  choose x hx₀ hxL hx using fun i => polarDirection_surj_unit (e i) (he i)
  have hc (i j : I) (hij : i ≠ j) (h : arcConflict (2 * Real.pi) (2 * θ) (x i) (x j)) :
      τ i * τ j = 0 := by
    have hangle := (angular_conflict_iff (hx₀ i) (hxL i) (hx₀ j) (hxL j)).mp h
    rw [hx i, hx j] at hangle
    exact horth i j hij (dist_lt_chord_of_angle_lt (he i) (he j) hθ hθπ hangle)
  have h := exact_arc_mass (L := 2 * Real.pi) (d := 2 * θ) (by linarith) (by linarith [Real.pi_pos])
    x hx₀ hxL ρ τ hρ hτ hdom hc
  rw [mul_div_mul_left Real.pi θ (by norm_num : (2 : ℝ) ≠ 0), hfloor, ← planar_sphericalCodeNumber ha] at h
  exact h

#print axioms planar_exactBound

end Journal.ExactSteering
