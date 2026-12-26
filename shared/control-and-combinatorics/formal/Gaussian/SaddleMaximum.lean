
import Gaussian.SteeringGain

namespace Journal.Gaussian

/-- Optimizing the signed mode gain in the displacement, with mass held fixed. -/
theorem scalarModeGain_shift_bound {a b C θ K m z : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hθ : 0 < θ) (hK : 0 < K) (hm : 0 < m) :
    let z₀ := (Real.log (K * θ / a) + (θ - 1) * Real.log m) / θ
    let D := C * (1 - Real.log b) - Real.log (K * θ / a) / θ - 1 / θ
    let η := C + (θ - 1) / θ
    scalarModeGain a b C θ K m z ≤ a * m * (D - η * Real.log m) ∧
      scalarModeGain a b C θ K m z₀ = a * m * (D - η * Real.log m) := by
  dsimp only
  let q := K * θ / a
  let z₀ := (Real.log q + (θ - 1) * Real.log m) / θ
  let D := C * (1 - Real.log b) - Real.log q / θ - 1 / θ
  let η := C + (θ - 1) / θ
  change scalarModeGain a b C θ K m z ≤ a * m * (D - η * Real.log m) ∧
    scalarModeGain a b C θ K m z₀ = a * m * (D - η * Real.log m)
  have hq : 0 < q := div_pos (mul_pos hK hθ) ha
  have hexp₀ : θ * Real.log m - θ * z₀ = Real.log m - Real.log q := by
    dsimp [z₀]
    field_simp [hθ.ne']
    ring
  have hpen₀ : K * Real.exp (θ * Real.log m - θ * z₀) = a * m / θ := by
    rw [hexp₀, Real.exp_sub, Real.exp_log hm, Real.exp_log hq]
    dsimp [q]
    field_simp [ha.ne', hK.ne', hθ.ne']
  have hpen :
      a * m / θ * (1 - θ * (z - z₀)) ≤
        K * Real.exp (θ * Real.log m - θ * z) := by
    calc
      _ ≤ (a * m / θ) * Real.exp (-θ * (z - z₀)) := by
        apply mul_le_mul_of_nonneg_left _ (div_pos (mul_pos ha hm) hθ).le
        simpa [neg_mul, add_comm] using Real.add_one_le_exp (-θ * (z - z₀))
      _ = _ := by
        rw [← hpen₀, mul_assoc, ← Real.exp_add]
        congr 2
        ring
  have heffort :
      a * m * (C * (1 - Real.log (b * m)) - z₀) - a * m / θ =
        a * m * (D - η * Real.log m) := by
    rw [Real.log_mul hb.ne' hm.ne']
    dsimp [D, η, z₀]
    ring
  have hshift :
      a * m * (C * (1 - Real.log (b * m)) - z) -
          a * m / θ * (1 - θ * (z - z₀)) =
        a * m * (C * (1 - Real.log (b * m)) - z₀) - a * m / θ := by
    field_simp [hθ.ne']
    ring
  constructor
  · unfold scalarModeGain
    exact (sub_le_sub_left hpen _).trans_eq (hshift.trans heffort)
  · unfold scalarModeGain
    rw [hpen₀, heffort]

/-- The scalar objective in r2 has an attained, strictly positive maximum for
positive crossover constant and positive escape exponent. -/
theorem scalarModeGain_exists_positive_maximum {a b C θ K : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hθ : 0 < θ) (hK : 0 < K)
    (hescape : 0 < C + (θ - 1) / θ) :
    ∃ m₀ > 0, ∃ z₀,
      0 < scalarModeGain a b C θ K m₀ z₀ ∧
      ∀ m > 0, ∀ z, scalarModeGain a b C θ K m z ≤
        scalarModeGain a b C θ K m₀ z₀ := by
  let D := C * (1 - Real.log b) - Real.log (K * θ / a) / θ - 1 / θ
  let η := C + (θ - 1) / θ
  let m₀ := Real.exp (D / η - 1)
  let z₀ := (Real.log (K * θ / a) + (θ - 1) * Real.log m₀) / θ
  have hη : 0 < η := hescape
  have hm₀ : 0 < m₀ := Real.exp_pos _
  have hlog₀ : Real.log m₀ = D / η - 1 := Real.log_exp _
  have hD : D = η * (1 + Real.log m₀) := by
    rw [hlog₀]
    field_simp [hη.ne']
    ring
  have hval : scalarModeGain a b C θ K m₀ z₀ = a * (η * m₀) := by
    calc
      _ = a * m₀ * (D - η * Real.log m₀) :=
        (scalarModeGain_shift_bound (z := z₀) ha hb hθ hK hm₀).2
      _ = _ := by
        conv_lhs => rw [hD]
        ring
  refine ⟨m₀, hm₀, z₀, hval ▸ mul_pos ha (mul_pos hη hm₀), ?_⟩
  intro m hm z
  have hlog := Real.log_le_sub_one_of_pos (div_pos hm₀ hm)
  rw [Real.log_div hm₀.ne' hm.ne'] at hlog
  have hr : m * (1 + Real.log m₀ - Real.log m) ≤ m₀ := by
    calc
      _ ≤ m * (m₀ / m) := mul_le_mul_of_nonneg_left (by linarith) hm.le
      _ = _ := by field_simp
  calc
    _ ≤ a * m * (D - η * Real.log m) := (scalarModeGain_shift_bound ha hb hθ hK hm).1
    _ = a * η * (m * (1 + Real.log m₀ - Real.log m)) := by rw [hD]; ring
    _ ≤ a * η * m₀ := mul_le_mul_of_nonneg_left hr (mul_pos ha hη).le
    _ = _ := by rw [hval]; ring

#print axioms scalarModeGain_shift_bound
#print axioms scalarModeGain_exists_positive_maximum

end Journal.Gaussian
