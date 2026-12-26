import ThreePoint.Forms

namespace Journal.ThreePoint

open Journal.Packed Journal.Packed.Poly

private theorem abs_le_one_of_guard {x : ℝ} (hl : -1 ≤ x) (hh : x ≤ 1 / 2) : |x| ≤ 1 :=
  abs_le.mpr ⟨hl, by linarith only [hh]⟩

private theorem guard_nonneg {x : ℝ} (hl : -1 ≤ x) (hh : x ≤ 1 / 2) :
    0 ≤ (1 + x) * (1 - 2 * x) :=
  mul_nonneg (by linarith only [hl]) (by linarith only [hh])

private theorem pairSq_at_nonneg (l₀ l₁ : List Poly) {u : ℝ} (hl : -1 ≤ u) (hh : u ≤ 1 / 2) :
    0 ≤ (pairSq l₀ l₁).atPoint u 0 0 := by
  simp only [pairSq, guardFactor, ev_mul, ev_add, ev_sub, ev_c, ev_X, Int.cast_ofNat]
  exact mul_nonneg (by norm_num) (add_nonneg (squares_nonneg l₀ u 0 0)
    (mul_nonneg (guard_nonneg hl hh) (squares_nonneg l₁ u 0 0)))

private theorem triSq_at_nonneg (l₀ l₁ l₂ l₃ l₄ : List Poly) {u v w : ℝ}
    (hul : -1 ≤ u) (huh : u ≤ 1 / 2) (hvl : -1 ≤ v) (hvh : v ≤ 1 / 2)
    (hwl : -1 ≤ w) (hwh : w ≤ 1 / 2)
    (hd : 0 ≤ 1 + 2 * u * v * w - u ^ 2 - v ^ 2 - w ^ 2) :
    0 ≤ (triSq l₀ l₁ l₂ l₃ l₄).atPoint u v w := by
  have ha := guard_nonneg hul huh
  have hb := guard_nonneg hvl hvh
  have hc := guard_nonneg hwl hwh
  simp only [triSq, guardFactor, detForm, ev_mul, ev_add, ev_sub, ev_sq, ev_c,
    ev_X, ev_Y, ev_Z, Int.cast_ofNat]
  have hlinear := mul_nonneg (add_nonneg (add_nonneg ha hb) hc) (squares_nonneg l₁ u v w)
  have hquadratic := mul_nonneg
    (add_nonneg (add_nonneg (mul_nonneg ha hb) (mul_nonneg hb hc)) (mul_nonneg ha hc))
    (squares_nonneg l₂ u v w)
  have hcubic := mul_nonneg (mul_nonneg (mul_nonneg ha hb) hc) (squares_nonneg l₃ u v w)
  have hdet := mul_nonneg hd (squares_nonneg l₄ u v w)
  exact mul_nonneg (by norm_num) <|
    add_nonneg (add_nonneg (add_nonneg (add_nonneg (squares_nonneg l₀ u v w) hlinear)
      hquadratic) hcubic) hdet

/-- A checked pair certificate implies the strict two-point inequality. -/
theorem two_bound (p b : Poly) (l₀ l₁ : List Poly) (p₁ shift : ℤ) (margin : ℕ) (err : Poly)
    (h : certificate (pairTest p b (pairSq l₀ l₁) p₁ shift margin) err margin = true)
    (u : ℝ) (hl : -1 ≤ u) (hh : u ≤ 1 / 2) :
    b.atPoint u 0 0 + p.atPoint u 0 0 + (p₁ : ℝ) + 23 * (shift : ℝ) < 0 := by
  have ht := certificate_sound _ _ _ h (abs_le_one_of_guard hl hh)
    (by norm_num : |(0 : ℝ)| ≤ 1) (by norm_num : |(0 : ℝ)| ≤ 1)
  simp only [pairTest, ev_add, ev_c, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast] at ht
  linarith only [ht, pairSq_at_nonneg l₀ l₁ hl hh]

/-- A checked triple certificate bounds the sum over the six ordered evaluations. -/
theorem three_bound (b : Poly) (l₀ l₁ l₂ l₃ l₄ : List Poly) (shift : ℤ) (margin : ℕ) (err : Poly)
    (h : certificate (triTest b (triSq l₀ l₁ l₂ l₃ l₄) shift margin) err margin = true)
    (u v w : ℝ) (hul : -1 ≤ u) (huh : u ≤ 1 / 2) (hvl : -1 ≤ v) (hvh : v ≤ 1 / 2)
    (hwl : -1 ≤ w) (hwh : w ≤ 1 / 2)
    (hd : 0 ≤ 1 + 2 * u * v * w - u ^ 2 - v ^ 2 - w ^ 2) :
    b.atPoint u v w + b.atPoint v u w + b.atPoint u w v + b.atPoint w u v +
      b.atPoint v w u + b.atPoint w v u ≤ 6 * (shift : ℝ) := by
  have ht := certificate_sound _ _ _ h (abs_le_one_of_guard hul huh)
    (abs_le_one_of_guard hvl hvh) (abs_le_one_of_guard hwl hwh)
  simp only [triTest, ev_add, ev_sub, ev_c, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, symm_at] at ht
  have hs {x y z : ℝ} := @triSq_at_nonneg l₀ l₁ l₂ l₃ l₄ x y z
  have huv := hs hul huh hvl hvh hwl hwh hd
  have hvw := hs hvl hvh hwl hwh hul huh (by convert hd using 1; ring)
  have hwu := hs hwl hwh hul huh hvl hvh (by convert hd using 1; ring)
  have hvu := hs hvl hvh hul huh hwl hwh (by convert hd using 1; ring)
  have hwv := hs hwl hwh hvl hvh hul huh (by convert hd using 1; ring)
  have huw := hs hul huh hwl hwh hvl hvh (by convert hd using 1; ring)
  apply le_of_lt
  linarith only [ht, huv, hvw, hwu, hvu, hwv, huw]

end Journal.ThreePoint

#print axioms Journal.ThreePoint.two_bound
#print axioms Journal.ThreePoint.three_bound
