import Lenses.GeneralGeometry
import Mathlib.Tactic.FinCases

namespace Journal.Lenses.General

noncomputable section

open Set MeasureTheory Journal.KernelBound
open scoped BigOperators InnerProductSpace ENNReal

variable {d : ℕ}

private def halfSum (u v : (Space d)) : (Space d) := (1 / 2 : ℝ) • (u + v)
private def halfDiff (u v : (Space d)) : (Space d) := (1 / 2 : ℝ) • (u - v)

private theorem half_norm_sq (u v : (Sphere d)) :
    ‖halfSum (d := d) u v‖ ^ 2 = (1 + ⟪(u : (Space d)), (v : (Space d))⟫_ℝ) / 2 ∧
    ‖halfDiff (d := d) u v‖ ^ 2 = (1 - ⟪(u : (Space d)), (v : (Space d))⟫_ℝ) / 2 := by
  constructor
  · rw [halfSum, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
      mul_pow, norm_add_sq_real, unit_norm, unit_norm]
    ring
  · rw [halfDiff, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
      mul_pow, norm_sub_sq_real, unit_norm, unit_norm]
    ring

private theorem half_inner (u v : (Sphere d)) : ⟪halfSum (d := d) u v, halfDiff (d := d) u v⟫_ℝ = 0 := by
  have hcomm : ⟪(v : (Space d)), (u : (Space d))⟫_ℝ = ⟪(u : (Space d)), (v : (Space d))⟫_ℝ := real_inner_comm _ _
  simp only [halfSum, halfDiff, real_inner_smul_left, real_inner_smul_right, inner_add_left,
    inner_sub_right, real_inner_self_eq_norm_sq, unit_norm, hcomm]
  ring

private def widths (l r : ℝ) : Fin (d + 3) → ℝ := Fin.cons 1 (Fin.cons l (fun _ => r))

private theorem box_real_volume (l r : ℝ) (hl : 0 ≤ l) (hr : 0 ≤ r) :
    (volume : Measure (Fin (d + 3) → ℝ)).real (Icc (fun i => -widths l r i) (widths l r)) =
      4 * l * (2 * r) ^ (d + 1) := by
  have h (i : Fin (d + 3)) : 0 ≤ widths l r i :=
    Fin.cases (by norm_num [widths]) (Fin.cases (by simpa [widths] using hl)
      (fun j => by simpa [widths] using hr)) i
  change (volume (Icc (fun i => -widths l r i) (widths l r) : Set (Fin (d + 3) → ℝ))).toReal = _
  rw [Real.volume_Icc_pi_toReal (fun i => by linarith [h i]), Fin.prod_univ_succ, Fin.prod_univ_succ]
  simp only [widths, Fin.cons_zero, Fin.cons_succ, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  ring

private theorem abs_coord_le_norm (B : OrthonormalBasis (Fin (d + 3)) ℝ (Space d)) (x : (Space d)) (i : Fin (d + 3)) :
    |coords B x i| ≤ ‖x‖ := by
  rw [coords_apply]
  simpa [B.orthonormal.norm_eq_one i] using abs_real_inner_le_norm (B i) x

private theorem lens_box_bound (B : OrthonormalBasis (Fin (d + 3)) ℝ (Space d)) (x : (Space d))
    {a b l : ℝ} (ha : 0 < a) (hb : b ≤ a) (hxl : ‖x‖ < 1)
    (hfirst : b * ‖x‖ ≤ a * coords B x 0) (hsecond : |coords B x 1| ≤ l) :
    coords B x ∈ Icc (fun i => -widths l (min 1 (√(2 * (a - b) / a))) i)
      (widths l (min 1 (√(2 * (a - b) / a)))) := by
  let R := ‖x‖
  let y := coords B x
  have hsum := coords_norm_sq B x
  change R ^ 2 = ∑ i, (y i) ^ 2 at hsum
  classical
  have h01 := abs_le.mp (abs_coord_le_norm B x 0)
  have hsmall : R - y 0 ≤ (a - b) / a := by
    apply (le_div_iff₀ ha).mpr
    have hh : (a - b) * R ≤ a - b :=
      mul_le_of_le_one_right (sub_nonneg.mpr hb) hxl.le
    nlinarith
  have hsmall₀ : 0 ≤ R - y 0 := sub_nonneg.mpr h01.2
  have hplus₀ : 0 ≤ R + y 0 := by linarith [h01.1]
  have hplus : R + y 0 ≤ 2 := by linarith [h01.2]
  have hsq : R ^ 2 - (y 0) ^ 2 ≤ 2 * (a - b) / a := by
    calc
      _ = (R - y 0) * (R + y 0) := by ring
      _ ≤ ((a - b) / a) * 2 := mul_le_mul hsmall hplus hplus₀ (div_nonneg (sub_nonneg.mpr hb) ha.le)
      _ = _ := by ring
  have htail (i : Fin (d + 3)) (hi : i ≠ 0) : |y i| ≤ min 1 (√(2 * (a - b) / a)) := by
    refine le_min ((abs_coord_le_norm B x i).trans hxl.le) ?_
    have hp : 0 ≤ 2 * (a - b) / a := div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hb)) ha.le
    apply (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp
    rw [sq_abs, Real.sq_sqrt hp]
    have he : (∑ j ∈ (Finset.univ.erase (0 : Fin (d + 3))), y j ^ 2) + y 0 ^ 2 = R ^ 2 := by
      rw [Finset.sum_erase_add _ _ (Finset.mem_univ _), ← hsum]
    have hi' : y i ^ 2 ≤ ∑ j ∈ (Finset.univ.erase (0 : Fin (d + 3))), y j ^ 2 :=
      Finset.single_le_sum (fun j _ => sq_nonneg (y j)) (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩)
    linarith
  have hi (i : Fin (d + 3)) : |y i| ≤ widths l (min 1 (√(2 * (a - b) / a))) i :=
    Fin.cases ((abs_coord_le_norm B x 0).trans hxl.le)
      (Fin.cases hsecond (fun j => htail j.succ.succ (Fin.succ_ne_zero _))) i
  exact ⟨fun i => (abs_le.mp (hi i)).1, fun i => (abs_le.mp (hi i)).2⟩

/-- Uniform overlap bound in the cosine thresholds.
    The normalized difference controls one thin coordinate, and the two
    coordinates orthogonal to the bisector plane are controlled in square. -/
theorem lens_volume_le (u v : (Sphere d)) {a b k : ℝ}
    (hb₀ : 0 < b) (hb : b ≤ a) (hk : 0 < k) (hka : k ^ 2 ≤ 1 - a ^ 2)
    (hsep : ⟪(u : (Space d)), (v : (Space d))⟫_ℝ ≤ 2 * a ^ 2 - 1) :
    (volume : Measure (Space d)).real (radialCone (dotCap u b ∩ dotCap v b)) ≤
      (4 * ((a - b) / k) * (2 * min 1 (√(2 * (a - b) / a))) ^ (d + 1)) := by
  let c := halfSum (d := d) u v
  let w := halfDiff (d := d) u v
  have ha : 0 < a := hb₀.trans_le hb
  obtain ⟨hc, hd⟩ := half_norm_sq u v
  change ‖c‖ ^ 2 = _ at hc
  change ‖w‖ ^ 2 = _ at hd
  have hcA : ‖c‖ ≤ a := (sq_le_sq₀ (norm_nonneg _) ha.le).mp (by linarith)
  have hdK : k ≤ ‖w‖ := (sq_le_sq₀ hk.le (norm_nonneg _)).mp (by linarith)
  rcases eq_or_ne c 0 with hcz | hcne
  · have hempty : radialCone (dotCap u b ∩ dotCap v b) = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      intro x hx
      rw [radialCone_inter, Set.mem_inter_iff, mem_dotCapCone, mem_dotCapCone] at hx
      have hcx : ⟪c, x⟫_ℝ = (⟪(u : (Space d)), x⟫_ℝ + ⟪(v : (Space d)), x⟫_ℝ) / 2 := by
        simp [c, halfSum, real_inner_smul_left, inner_add_left]; ring
      rw [hcz, inner_zero_left] at hcx
      linarith [mul_pos hb₀ hx.1.1, hx.1.2.2, hx.2.2.2]
    rw [hempty, measureReal_empty]
    positivity
  have hc₀ : 0 < ‖c‖ := norm_pos_iff.mpr hcne
  have hd₀ : 0 < ‖w‖ := hk.trans_le hdK
  let m := ‖c‖⁻¹ • c
  let n := ‖w‖⁻¹ • w
  have hm : ‖m‖ = 1 := unit_norm (radialDirection c hc₀)
  have hn : ‖n‖ = 1 := unit_norm (radialDirection w hd₀)
  have hmn : ⟪m, n⟫_ℝ = 0 := by simp [m, n, real_inner_smul_left, real_inner_smul_right, c, w, half_inner]
  obtain ⟨B, hBm, hBn⟩ := frame m n hm hn hmn
  let l := (a - b) / k
  let r := min 1 (√(2 * (a - b) / a))
  let Q : Set (Fin (d + 3) → ℝ) := Icc (fun i => -widths l r i) (widths l r)
  have hsubset : radialCone (dotCap u b ∩ dotCap v b) ⊆ coords B ⁻¹' Q := by
    intro x hx
    rw [radialCone_inter, Set.mem_inter_iff, mem_dotCapCone, mem_dotCapCone] at hx
    have hcx : ⟪c, x⟫_ℝ = (⟪(u : (Space d)), x⟫_ℝ + ⟪(v : (Space d)), x⟫_ℝ) / 2 := by
      simp [c, halfSum, real_inner_smul_left, inner_add_left]; ring
    have hdx : ⟪w, x⟫_ℝ = (⟪(u : (Space d)), x⟫_ℝ - ⟪(v : (Space d)), x⟫_ℝ) / 2 := by
      simp [w, halfDiff, real_inner_smul_left, inner_sub_left]; ring
    have hcm : ‖c‖ * coords B x 0 = ⟪c, x⟫_ℝ := by
      rw [coords_apply, hBm]
      change ‖c‖ * ⟪‖c‖⁻¹ • c, x⟫_ℝ = _
      rw [real_inner_smul_left, ← mul_assoc, mul_inv_cancel₀ hc₀.ne', one_mul]
    have hdn : ‖w‖ * coords B x 1 = ⟪w, x⟫_ℝ := by
      rw [coords_apply, hBn]
      change ‖w‖ * ⟪‖w‖⁻¹ • w, x⟫_ℝ = _
      rw [real_inner_smul_left, ← mul_assoc, mul_inv_cancel₀ hd₀.ne', one_mul]
    have hm₀ : 0 ≤ coords B x 0 := by
      apply nonneg_of_mul_nonneg_left ?_ hc₀
      rw [mul_comm (coords B x 0), hcm, hcx]
      linarith [mul_pos hb₀ hx.1.1, hx.1.2.2, hx.2.2.2]
    have hfirst : b * ‖x‖ ≤ a * coords B x 0 := by
      apply le_trans _ (mul_le_mul_of_nonneg_right hcA hm₀)
      rw [hcm, hcx]
      linarith [hx.1.2.2, hx.2.2.2]
    have hdabs : |⟪w, x⟫_ℝ| ≤ ⟪c, x⟫_ℝ - b * ‖x‖ := by
      rw [abs_le, hcx, hdx]
      constructor <;> linarith [hx.1.2.2, hx.2.2.2]
    have hcle : ⟪c, x⟫_ℝ ≤ a * ‖x‖ :=
      (real_inner_le_norm c x).trans (mul_le_mul_of_nonneg_right hcA (norm_nonneg x))
    have hsecond : |coords B x 1| ≤ l := by
      apply (le_div_iff₀ hk).mpr
      calc
        _ ≤ |coords B x 1| * ‖w‖ := mul_le_mul_of_nonneg_left hdK (abs_nonneg _)
        _ = |⟪w, x⟫_ℝ| := by rw [← hdn, abs_mul, abs_of_pos hd₀, mul_comm]
        _ ≤ (a - b) * ‖x‖ := by nlinarith
        _ ≤ _ := mul_le_of_le_one_right (sub_nonneg.mpr hb) hx.1.2.1.le
    exact lens_box_bound B x ha hb hx.1.2.1 hfirst hsecond
  have hpre : (volume : Measure (Space d)) (coords B ⁻¹' Q) = volume Q :=
    (coords_preserving B).measure_preimage measurableSet_Icc.nullMeasurableSet
  have hfin : (volume : Measure (Space d)) (coords B ⁻¹' Q) ≠ ∞ := by
    rw [hpre]
    have hQ : IsCompact Q := isCompact_Icc
    exact hQ.measure_lt_top.ne
  refine (measureReal_mono hsubset hfin).trans_eq ?_
  have hl : 0 ≤ l := div_nonneg (sub_nonneg.mpr hb) hk.le
  have hr : 0 ≤ r := le_min (by norm_num) (Real.sqrt_nonneg _)
  change ((volume : Measure (Space d)) (coords B ⁻¹' Q)).toReal = _
  rw [hpre]
  change (volume : Measure (Fin (d + 3) → ℝ)).real Q = _
  exact box_real_volume l r hl hr

/-- The overlap estimate for normalized surface measure. -/
theorem lens_overlap_le (u v : (Sphere d)) {a b k : ℝ}
    (hb₀ : 0 < b) (hb : b ≤ a) (hk : 0 < k) (hka : k ^ 2 ≤ 1 - a ^ 2)
    (hsep : ⟪(u : (Space d)), (v : (Space d))⟫_ℝ ≤ 2 * a ^ 2 - 1) :
    (sphereProb d).real (dotCap u b ∩ dotCap v b) ≤ (4 * ((a - b) / k) * (2 * min 1 (√(2 * (a - b) / a))) ^ (d + 1)) / ballMass d := by
  rw [sphereProb_real_eq _ ((measurableSet_dotCap u b).inter (measurableSet_dotCap v b))]
  exact div_le_div_of_nonneg_right (lens_volume_le u v hb₀ hb hk hka hsep) (ballMass_pos (d := d)).le

end
end Journal.Lenses.General

#print axioms Journal.Lenses.General.lens_volume_le
#print axioms Journal.Lenses.General.lens_overlap_le


