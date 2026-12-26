
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Journal.Gaussian

/-- Scalar one-mode objective in r2 §1 and §3.2, for positive mass m. -/
noncomputable def scalarModeGain (a b C θ K m z : ℝ) : ℝ :=
  a * m * (C * (1 - Real.log (b * m)) - z) -
    K * Real.exp (θ * Real.log m - θ * z)

/-- The local objective in r2 §4.3, with positive rare activation w and
positive receiver marginal β. -/
noncomputable def steeringModeGain (a b C θ K w β m z : ℝ) : ℝ :=
  a * (w * m) * (C * (1 - Real.log (b * m)) - z) -
    K * Real.exp ((1 - θ) * Real.log β + θ * Real.log (w * m) - θ * z)

/-- The weight w^(a−1)/β^(a−2), expressed via logarithms on positive inputs. -/
noncomputable def steeringWeight (a w β : ℝ) : ℝ :=
  Real.exp ((a - 1) * Real.log w - (a - 2) * Real.log β)

theorem steeringWeight_pos (a w β : ℝ) : 0 < steeringWeight a w β :=
  Real.exp_pos _

/-- The exact saddle rescaling of r2 §4.3 and §7.3. It preserves the signed
effort term and rescales the Gaussian crossover penalty by the same γ. -/
theorem steeringModeGain_rescale {a b C θ K w β m z : ℝ}
    (hb : 0 < b) (hw : 0 < w) (hm : 0 < m)
    (hC : C * (a - 2) = 1) (hθ : θ * a = a - 1) :
    let γ := steeringWeight a w β
    steeringModeGain a b C θ K w β (γ * m / w) (z - C * Real.log (γ / w)) =
      γ * scalarModeGain a b C θ K m z := by
  dsimp only
  let γ := steeringWeight a w β
  change steeringModeGain a b C θ K w β (γ * m / w) (z - C * Real.log (γ / w)) =
    γ * scalarModeGain a b C θ K m z
  have hγ := steeringWeight_pos a w β
  have hmass : w * (γ * m / w) = γ * m := by field_simp
  have hlog : Real.log (b * (γ * m / w)) =
      Real.log (b * m) + Real.log (γ / w) := by
    rw [show b * (γ * m / w) = (b * m) * (γ / w) by ring,
      Real.log_mul (mul_pos hb hm).ne' (div_pos hγ hw).ne']
  have hrelation₂ : (θ * C - (1 - θ)) * (a - 2) = 1 - θ := by
    nlinarith only [congrArg (fun x : ℝ => θ * x) hC, hθ]
  have hrelation₁ : (θ * C - (1 - θ)) * (a - 1) = θ * C := by
    nlinarith only [hrelation₂]
  have hweight : (θ * C - (1 - θ)) * Real.log γ =
      θ * C * Real.log w - (1 - θ) * Real.log β := by
    rw [show Real.log γ = (a - 1) * Real.log w - (a - 2) * Real.log β from by
      exact Real.log_exp _]
    rw [mul_sub, ← mul_assoc, ← mul_assoc, hrelation₁, hrelation₂]
  have hexponent :
      (1 - θ) * Real.log β + θ * Real.log (γ * m) -
          θ * (z - C * Real.log (γ / w)) =
        Real.log γ + (θ * Real.log m - θ * z) := by
    have he :
        (1 - θ) * Real.log β + θ * (Real.log γ + Real.log m) -
            θ * (z - C * (Real.log γ - Real.log w)) -
            (Real.log γ + (θ * Real.log m - θ * z)) =
          (θ * C - (1 - θ)) * Real.log γ -
            (θ * C * Real.log w - (1 - θ) * Real.log β) := by ring
    rw [Real.log_mul hγ.ne' hm.ne', Real.log_div hγ.ne' hw.ne']
    exact sub_eq_zero.mp (he.trans (sub_eq_zero.mpr hweight))
  unfold steeringModeGain scalarModeGain
  rw [hmass, hlog, hexponent, Real.exp_add, Real.exp_log hγ]
  ring

/-- The rescaling is onto the positive-mass parameter domain, so it transfers
a scalar maximum exactly, not just its value at a selected test point. -/
theorem steering_maximum_of_scalar_maximum {a b C θ K w β m₀ z₀ : ℝ}
    (hb : 0 < b) (hw : 0 < w) (hm₀ : 0 < m₀)
    (hC : C * (a - 2) = 1) (hθ : θ * a = a - 1)
    (hmax : ∀ m > 0, ∀ z, scalarModeGain a b C θ K m z ≤
      scalarModeGain a b C θ K m₀ z₀) :
    ∃ m₁ > 0, ∃ z₁,
      steeringModeGain a b C θ K w β m₁ z₁ =
        steeringWeight a w β * scalarModeGain a b C θ K m₀ z₀ ∧
      ∀ m > 0, ∀ z, steeringModeGain a b C θ K w β m z ≤
        steeringModeGain a b C θ K w β m₁ z₁ := by
  let γ := steeringWeight a w β
  have hγ := steeringWeight_pos a w β
  refine ⟨γ * m₀ / w, div_pos (mul_pos hγ hm₀) hw,
    z₀ - C * Real.log (γ / w), steeringModeGain_rescale hb hw hm₀ hC hθ, ?_⟩
  intro m hm z
  have hnew := div_pos (mul_pos hw hm) hγ
  have hmass : γ * (w * m / γ) / w = m := by field_simp [show γ ≠ 0 from hγ.ne', hw.ne']
  have hshift : z + C * Real.log (γ / w) - C * Real.log (γ / w) = z := by ring
  have hrescale := steeringModeGain_rescale (β := β) (K := K) (z := z + C * Real.log (γ / w))
    hb hw hnew hC hθ
  change steeringModeGain a b C θ K w β (γ * (w * m / γ) / w)
    (z + C * Real.log (γ / w) - C * Real.log (γ / w)) =
      γ * scalarModeGain a b C θ K (w * m / γ) (z + C * Real.log (γ / w)) at hrescale
  rw [hmass, hshift] at hrescale
  rw [hrescale, steeringModeGain_rescale hb hw hm₀ hC hθ]
  exact mul_le_mul_of_nonneg_left (hmax _ hnew _) hγ.le

#print axioms steeringModeGain_rescale
#print axioms steering_maximum_of_scalar_maximum

end Journal.Gaussian
