import Planar.Angles
import Gaussian.CodeCardinality

namespace Journal.Planar

open Journal.Gaussian
open scoped InnerProductSpace

private noncomputable def regularAngle {n : ℕ} (i : Fin n) : ℝ :=
  (2 * Real.pi) * (i.val : ℝ) / (n : ℝ)

private theorem regularAngle_range {n : ℕ} (i : Fin n) :
    0 ≤ regularAngle i ∧ regularAngle i < 2 * Real.pi := by
  have hn : 0 < (n : ℝ) := by exact_mod_cast (i.isLt.pos)
  have hi : (i.val : ℝ) < (n : ℝ) := by exact_mod_cast i.isLt
  exact ⟨by unfold regularAngle; positivity,
    (div_lt_iff₀ hn).mpr (mul_lt_mul_of_pos_left hi (by positivity))⟩

private theorem regularAngle_separation {n : ℕ} {θ : ℝ}
    (hnθ : (n : ℝ) * θ ≤ Real.pi) {i j : Fin n} (hij : i ≠ j) :
    ¬arcConflict (2 * Real.pi) (2 * θ) (regularAngle i) (regularAngle j) := by
  wlog horder : i < j generalizing i j
  · exact arcConflict_symm.not.mpr (this hij.symm (lt_of_le_of_ne (le_of_not_gt horder) hij.symm))
  have hn : 0 < (n : ℝ) := by exact_mod_cast (i.isLt.pos)
  have h₁ : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by
    exact_mod_cast (Nat.succ_le_of_lt horder)
  have h₂ : (j.val : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt j.isLt)
  have hi₀ : (0 : ℝ) ≤ i.val := Nat.cast_nonneg _
  have hd : 0 ≤ (j.val : ℝ) - (i.val : ℝ) := by linarith
  have he : |regularAngle i - regularAngle j| =
      2 * Real.pi * ((j.val : ℝ) - i.val) / n := by
    have hh : regularAngle i - regularAngle j =
        -(2 * Real.pi * ((j.val : ℝ) - i.val) / n) := by
      simp only [regularAngle, mul_sub, sub_div, neg_sub]
    rw [hh, abs_neg, abs_of_nonneg (by positivity)]
  have hlow : 2 * θ ≤ 2 * Real.pi * ((j.val : ℝ) - i.val) / n := by
    rw [le_div_iff₀ hn]
    have hbound := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ (j.val : ℝ) - i.val by linarith)
      (show 0 ≤ 2 * Real.pi by positivity)
    nlinarith only [hbound, hnθ]
  have hhigh : 2 * Real.pi * ((j.val : ℝ) - i.val) / n ≤ 2 * Real.pi - 2 * θ := by
    rw [div_le_iff₀ hn]
    have hbound := mul_le_mul_of_nonneg_left
      (show (j.val : ℝ) - i.val ≤ (n : ℝ) - 1 by linarith)
      (show 0 ≤ 2 * Real.pi by positivity)
    nlinarith only [hbound, hnθ]
  unfold arcConflict
  rw [he, not_or, not_lt, not_lt]
  exact ⟨hlow, by linarith⟩

/-- The angular packing bound is attained by an equally spaced polygon. -/
theorem regular_planar_code {θ : ℝ} (hθ : 0 < θ) :
    ∃ e : Fin ⌊Real.pi / θ⌋₊ → EuclideanSpace ℝ (Fin 2),
      (∀ i, ‖e i‖ = 1) ∧ ∀ i j, i ≠ j → 2 * θ ≤ InnerProductGeometry.angle (e i) (e j) := by
  have hnθ : (⌊Real.pi / θ⌋₊ : ℝ) * θ ≤ Real.pi :=
    (le_div_iff₀ hθ).mp (Nat.floor_le (div_nonneg Real.pi_pos.le hθ.le))
  refine ⟨fun i => polarDirection (regularAngle i), fun _ => polarDirection_norm _, ?_⟩
  intro i j hij
  rw [← not_lt, ← angular_conflict_iff (regularAngle_range i).1 (regularAngle_range i).2
    (regularAngle_range j).1 (regularAngle_range j).2]
  exact regularAngle_separation hnθ hij

private theorem unit_chord_iff_angle {a : ℝ} (ha : 1 < a)
    {u v : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    2 ≤ dist (a • u) (a • v) ↔ 2 * Real.arcsin (1 / a) ≤ InnerProductGeometry.angle u v := by
  have hap : 0 < a := by linarith
  let angle := InnerProductGeometry.angle u v
  let θ := Real.arcsin (1 / a)
  have ha₀ : -1 ≤ 1 / a := by linarith [show (0 : ℝ) ≤ 1 / a by positivity]
  have ha₁ : 1 / a ≤ 1 := (div_le_iff₀ hap).mpr (by linarith)
  have hθ₀ : 0 ≤ θ := Real.arcsin_nonneg.mpr (by positivity)
  have hθπ : θ ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two _
  have hsin : Real.sin θ = 1 / a := Real.sin_arcsin ha₀ ha₁
  have hcos : Real.cos (2 * θ) = 1 - 2 * (1 / a) ^ 2 := by
    rw [Real.cos_two_mul', ← hsin]
    nlinarith [Real.sin_sq_add_cos_sq θ]
  have hdist : dist (a • u) (a • v) = a * ‖u - v‖ := by
    rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hap]
  have hnorm : ‖u - v‖ ^ 2 = 2 - 2 * Real.cos angle := by
    have hinner : Real.cos angle = ⟪u, v⟫_ℝ := by
      change Real.cos (InnerProductGeometry.angle u v) = _
      rw [InnerProductGeometry.cos_angle, hu, hv, mul_one, div_one]
    rw [norm_sub_sq_real, hu, hv, hinner]
    ring
  have hm : 2 * θ ∈ Set.Icc 0 Real.pi := ⟨by linarith, by linarith⟩
  have hn : angle ∈ Set.Icc 0 Real.pi :=
    ⟨InnerProductGeometry.angle_nonneg _ _, InnerProductGeometry.angle_le_pi _ _⟩
  change 2 ≤ dist (a • u) (a • v) ↔ 2 * θ ≤ angle
  rw [hdist, ← div_le_iff₀' hap, ← sq_le_sq₀ (by positivity : 0 ≤ 2 / a) (norm_nonneg _),
    hnorm, ← Real.strictAntiOn_cos.le_iff_ge hn hm]
  change (2 / a) ^ 2 ≤ 2 - 2 * Real.cos angle ↔ Real.cos angle ≤ Real.cos (2 * θ)
  rw [hcos]
  have hscale : (2 / a) ^ 2 = 4 * (1 / a) ^ 2 := by ring
  rw [hscale]
  constructor <;> intro h <;> linarith

/-- The exact planar spherical code coefficient at a physical radius greater than one. -/
theorem planar_sphericalCodeNumber {a : ℝ} (ha : 1 < a) :
    sphericalCodeNumber 2 a = ⌊Real.pi / Real.arcsin (1 / a)⌋₊ := by
  let θ := Real.arcsin (1 / a)
  change sphericalCodeNumber 2 a = ⌊Real.pi / θ⌋₊
  have hap : 0 < a := by linarith
  have hθ : 0 < θ := Real.arcsin_pos.mpr (by positivity)
  have hθπ : θ ≤ Real.pi := by linarith [Real.arcsin_le_pi_div_two (1 / a), Real.pi_pos]
  obtain ⟨code, hcode⟩ := (sphericalCodeNumber_spec 2 a).1
  let e i := a⁻¹ • code i
  have hunit (i) : ‖e i‖ = 1 := by
    have hn := Metric.mem_sphere.mp (hcode.1 i)
    rw [dist_zero_right] at hn
    change ‖a⁻¹ • code i‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hap), hn, inv_mul_cancel₀ hap.ne']
  have hback (i) : a • e i = code i := by
    change a • (a⁻¹ • code i) = code i
    rw [smul_smul, mul_inv_cancel₀ hap.ne', one_smul]
  choose x hx₀ hxL hex using fun i => polarDirection_surj_unit (e i) (hunit i)
  have hp : (↑(Finset.univ : Finset (Fin (sphericalCodeNumber 2 a))) : Set _).Pairwise
      (fun i j => ¬arcConflict (2 * Real.pi) (2 * θ) (x i) (x j)) := by
    intro i _ j _ hij
    rw [angular_conflict_iff (hx₀ i) (hxL i) (hx₀ j) (hxL j), hex i, hex j, not_lt,
      ← unit_chord_iff_angle ha (hunit i) (hunit j), hback i, hback j]
    exact hcode.2 hij
  apply le_antisymm
  · have h := arc_packing_card (show 0 < 2 * θ by linarith) (show 2 * θ ≤ 2 * Real.pi by linarith)
      x hx₀ hxL Finset.univ hp
    simpa [mul_div_mul_left Real.pi θ (by norm_num : (2 : ℝ) ≠ 0)] using h
  · obtain ⟨u, hu, hangle⟩ := regular_planar_code hθ
    apply (sphericalCodeNumber_spec 2 a).2 (f := fun i => a • u i)
    refine ⟨fun i => ?_, fun {i j} hij => ?_⟩
    · rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hap, hu i, mul_one]
    · exact (unit_chord_iff_angle ha (hu i) (hu j)).mpr (hangle i j hij)

#print axioms Journal.Planar.regular_planar_code
#print axioms Journal.Planar.planar_sphericalCodeNumber

end Journal.Planar
