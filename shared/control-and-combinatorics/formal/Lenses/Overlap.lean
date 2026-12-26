import Lenses.Geometry
import Lenses.GeneralOverlap

namespace Journal.Lenses

noncomputable section

open MeasureTheory
open scoped InnerProductSpace

/-- The four-dimensional overlap estimate with its explicit quadratic constant. -/
theorem lens_volume_le (u v : Sphere) {a b k : ℝ}
    (hb₀ : 0 < b) (hb : b ≤ a) (hk : 0 < k) (hka : k ^ 2 ≤ 1 - a ^ 2)
    (hsep : ⟪(u : Space), (v : Space)⟫_ℝ ≤ 2 * a ^ 2 - 1) :
    (volume : Measure Space).real (radialCone (dotCap u b ∩ dotCap v b)) ≤
      32 * (a - b) ^ 2 / (k * a) := by
  refine (General.lens_volume_le (d := 1) u v hb₀ hb hk hka hsep).trans ?_
  let r := √(2 * (a - b) / a)
  have ha : 0 < a := hb₀.trans_le hb
  have hl : 0 ≤ (a - b) / k := div_nonneg (sub_nonneg.mpr hb) hk.le
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  change 4 * ((a - b) / k) * (2 * min 1 r) ^ 2 ≤ _
  have hp : (2 * min 1 r) ^ 2 ≤ (2 * r) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg (by norm_num) (le_min zero_le_one hr))
      (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)) 2
  calc
    _ ≤ 4 * ((a - b) / k) * (2 * r) ^ 2 := mul_le_mul_of_nonneg_left hp (by positivity)
    _ = _ := by
      rw [mul_pow, show r ^ 2 = 2 * (a - b) / a from Real.sq_sqrt (by positivity)]
      field_simp
      ring

/-- The four-dimensional overlap estimate for normalized surface measure. -/
theorem lens_overlap_le (u v : Sphere) {a b k : ℝ}
    (hb₀ : 0 < b) (hb : b ≤ a) (hk : 0 < k) (hka : k ^ 2 ≤ 1 - a ^ 2)
    (hsep : ⟪(u : Space), (v : Space)⟫_ℝ ≤ 2 * a ^ 2 - 1) :
    sphereProb.real (dotCap u b ∩ dotCap v b) ≤ 32 * (a - b) ^ 2 / (k * a) / ballMass := by
  rw [sphereProb_real_eq _ ((measurableSet_dotCap u b).inter (measurableSet_dotCap v b))]
  exact div_le_div_of_nonneg_right (lens_volume_le u v hb₀ hb hk hka hsep) ballMass_pos.le

end
end Journal.Lenses

#print axioms Journal.Lenses.lens_volume_le
#print axioms Journal.Lenses.lens_overlap_le
