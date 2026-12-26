import Planar.Arcs
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin

namespace Journal.Planar

open scoped InnerProductSpace

/-- Coordinates of the unit direction corresponding to a circular angle. -/
noncomputable def polarDirection (x : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.cos x, Real.sin x]

private theorem plane_inner (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, v⟫_ℝ = u.ofLp 0 * v.ofLp 0 + u.ofLp 1 * v.ofLp 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Fin.sum_univ_two]
  ring

theorem polarDirection_inner (x y : ℝ) :
    ⟪polarDirection x, polarDirection y⟫_ℝ = Real.cos (x - y) := by
  rw [plane_inner, Real.cos_sub]
  rfl

theorem polarDirection_norm (x : ℝ) : ‖polarDirection x‖ = 1 := by
  have h := polarDirection_inner x x
  rw [real_inner_self_eq_norm_sq, sub_self, Real.cos_zero] at h
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using h)

theorem polarDirection_surj_unit (u : EuclideanSpace ℝ (Fin 2)) (hu : ‖u‖ = 1) :
    ∃ x : ℝ, 0 ≤ x ∧ x < 2 * Real.pi ∧ polarDirection x = u := by
  have hc := plane_inner u u
  rw [real_inner_self_eq_norm_sq, hu] at hc
  let p := u.ofLp 0
  let q := u.ofLp 1
  change (1 : ℝ) ^ 2 = p * p + q * q at hc
  have hp₀ : -1 ≤ p := by nlinarith [sq_nonneg q]
  have hp₁ : p ≤ 1 := by nlinarith [sq_nonneg q]
  let θ := Real.arccos p
  have hθ₀ : 0 ≤ θ := Real.arccos_nonneg _
  have hθπ : θ ≤ Real.pi := Real.arccos_le_pi _
  have hcos : Real.cos θ = p := Real.cos_arccos hp₀ hp₁
  have hsin : Real.sin θ = |q| := by
    rw [show θ = Real.arccos p from rfl, Real.sin_arccos,
      show 1 - p ^ 2 = q ^ 2 by nlinarith only [hc], Real.sqrt_sq_eq_abs]
  have heq (x : ℝ) (hx : Real.cos x = p) (hy : Real.sin x = q) : polarDirection x = u := by
    apply WithLp.ofLp_injective
    funext i
    have hi : i = 0 ∨ i = 1 := by revert i; decide
    rcases hi with rfl | rfl
    · exact hx
    · exact hy
  by_cases hq : 0 ≤ q
  · refine ⟨θ, hθ₀, by linarith [Real.pi_pos], heq θ hcos ?_⟩
    simpa only [abs_of_nonneg hq] using hsin
  · have hθ : 0 < θ := by
      by_contra h
      have hz : θ = 0 := le_antisymm (not_lt.mp h) hθ₀
      have hq' : |q| = 0 := by simpa [hz] using hsin.symm
      exact hq (le_of_eq (abs_eq_zero.mp hq').symm)
    refine ⟨2 * Real.pi - θ, by linarith, by linarith, heq _ ?_ ?_⟩
    · rwa [Real.cos_two_pi_sub]
    · rw [Real.sin_two_pi_sub, hsin, abs_of_neg (lt_of_not_ge hq), neg_neg]

/-- The angle of two polar representatives is the shorter circular gap. -/
theorem polarDirection_angle {x y : ℝ} (hx₀ : 0 ≤ x) (hx : x < 2 * Real.pi)
    (hy₀ : 0 ≤ y) (hy : y < 2 * Real.pi) :
    InnerProductGeometry.angle (polarDirection x) (polarDirection y) =
      min |x - y| (2 * Real.pi - |x - y|) := by
  rw [InnerProductGeometry.angle, polarDirection_inner, polarDirection_norm, polarDirection_norm,
    mul_one, div_one, ← Real.cos_abs (x - y)]
  have hb : |x - y| < 2 * Real.pi := by rw [abs_lt]; constructor <;> linarith
  by_cases h : |x - y| ≤ Real.pi
  · rw [min_eq_left (by linarith), Real.arccos_cos (abs_nonneg _) h]
  · rw [min_eq_right (by linarith [lt_of_not_ge h]), ← Real.cos_two_pi_sub,
      Real.arccos_cos (by linarith) (by linarith [lt_of_not_ge h])]

theorem angular_conflict_iff {x y θ : ℝ} (hx₀ : 0 ≤ x) (hx : x < 2 * Real.pi)
    (hy₀ : 0 ≤ y) (hy : y < 2 * Real.pi) :
    arcConflict (2 * Real.pi) (2 * θ) x y ↔
      InnerProductGeometry.angle (polarDirection x) (polarDirection y) < 2 * θ := by
  rw [polarDirection_angle hx₀ hx hy₀ hy, min_lt_iff]
  rfl

/-- The floor in §8.2 is preserved when decreasing the cutoff slightly,
also when `π / θ` is an integer. -/
theorem exists_smaller_same_floor {θ : ℝ} (hθ : 0 < θ) :
    ∃ θ' : ℝ, 0 < θ' ∧ θ' < θ ∧ ⌊Real.pi / θ'⌋₊ = ⌊Real.pi / θ⌋₊ := by
  let k := ⌊Real.pi / θ⌋₊
  have hk : Real.pi / θ < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  have hk' : 0 < (k : ℝ) + 1 := by positivity
  have hl : Real.pi / ((k : ℝ) + 1) < θ :=
    (div_lt_iff₀ hk').mpr (by simpa only [mul_comm] using (div_lt_iff₀ hθ).mp hk)
  obtain ⟨θ', hlow, hhigh⟩ := exists_between hl
  have hθ' : 0 < θ' := (div_pos Real.pi_pos hk').trans hlow
  have hquot : Real.pi / θ ≤ Real.pi / θ' := div_le_div_of_nonneg_left Real.pi_pos.le hθ' hhigh.le
  have hquot' : Real.pi / θ' < (k : ℝ) + 1 :=
    (div_lt_iff₀ hθ').mpr (by simpa only [mul_comm] using (div_lt_iff₀ hk').mp hlow)
  refine ⟨θ', hθ', hhigh, le_antisymm ?_ (Nat.floor_mono hquot)⟩
  exact Nat.lt_succ_iff.mp ((Nat.floor_lt (div_nonneg Real.pi_pos.le hθ'.le)).mpr (by simpa using hquot'))

#print axioms Journal.Planar.polarDirection_surj_unit
#print axioms Journal.Planar.angular_conflict_iff
#print axioms Journal.Planar.exists_smaller_same_floor

end Journal.Planar
