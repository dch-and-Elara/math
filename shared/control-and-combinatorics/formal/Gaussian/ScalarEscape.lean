
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith

namespace Journal.Gaussian

/-- The linear exponent separation in the saddle escape argument of r2 §3.2.
Here x is log m and z is the plateau shift. A bound on C*x+z comes from
positive effort; the negative part of x is kept explicit. -/
theorem scalarEscape_exponent_gap {C θ : ℝ}
    (hC : 0 ≤ C) (hθ : 0 < θ) (hgap : 0 < θ * (C + 1) - 1) :
    ∃ k > 0, ∃ B > 0, ∀ x z M : ℝ, 0 ≤ M → C * x + z ≤ M →
      k * (|x| + |z|) ≤ θ * (x - z) - x + B * (max (-x) 0 + M) := by
  let η := θ * (C + 1) - 1
  let k := min θ (η / (1 + C))
  let B := k * (1 + C) + η + θ + k
  have hC1 : 0 < 1 + C := by linarith
  have hk : 0 < k := lt_min hθ (div_pos hgap hC1)
  have hkθ : k ≤ θ := min_le_left _ _
  have hkη : k * (1 + C) ≤ η := (le_div_iff₀ hC1).mp (min_le_right _ _)
  have hB : 0 < B := by
    dsimp [B, η]
    linarith [mul_pos hk hC1]
  refine ⟨k, hk, B, hB, ?_⟩
  intro x z M hM hpot
  let p := max x 0
  let n := max (-x) 0
  let s := M - (C * x + z)
  have hs : 0 ≤ s := sub_nonneg.mpr hpot
  have hp : 0 ≤ p := le_max_right _ _
  have hn : 0 ≤ n := le_max_right _ _
  have hx : x = p - n := by
    by_cases h : 0 ≤ x
    · simp [p, n, max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
    · have h' : x ≤ 0 := le_of_not_ge h
      simp [p, n, max_eq_right h', max_eq_left (neg_nonneg.mpr h')]
  have habsx : |x| = p + n := by
    by_cases h : 0 ≤ x
    · simp [p, n, abs_of_nonneg h, max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
    · have h' : x ≤ 0 := le_of_not_ge h
      simp [p, n, abs_of_nonpos h', max_eq_right h', max_eq_left (neg_nonneg.mpr h')]
  have hz : z = (M - s) - C * x := by dsimp [s]; ring
  have habsz : |z| ≤ M + s + C * |x| := by
    conv_lhs => rw [hz]
    calc
      _ ≤ |M - s| + |C * x| := abs_sub _ _
      _ ≤ M + s + C * |x| := by
        rw [abs_mul, abs_of_nonneg hC]
        exact add_le_add (by simpa [abs_of_nonneg hM, abs_of_nonneg hs] using abs_sub M s) le_rfl
  have hlinear : θ * (x - z) - x = η * p + θ * s - η * n - θ * M := by
    rw [hz, hx]
    dsimp [η]
    ring
  have hBp : k * (1 + C) + η ≤ B := by dsimp [B]; linarith
  have hBM : θ + k ≤ B := by
    dsimp [B, η]
    linarith [mul_pos hk hC1]
  calc
    _ ≤ k * (|x| + (M + s + C * |x|)) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl habsz) hk.le
    _ = (k * (1 + C)) * p + k * s + (k * (1 + C)) * n + k * M := by
      rw [habsx]
      ring
    _ ≤ η * p + θ * s + (k * (1 + C)) * n + k * M := by
      linarith [mul_le_mul_of_nonneg_right hkη hp, mul_le_mul_of_nonneg_right hkθ hs]
    _ ≤ _ := by
      rw [hlinear]
      change _ ≤ η * p + θ * s - η * n - θ * M + B * (n + M)
      nlinarith only [mul_le_mul_of_nonneg_right hBp hn, mul_le_mul_of_nonneg_right hBM hM]

#print axioms scalarEscape_exponent_gap

end Journal.Gaussian
