import KernelBound.StrictBound
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

namespace Journal.Lenses.General

noncomputable section

open Set MeasureTheory Metric Journal.KernelBound
open scoped Pointwise ENNReal InnerProductSpace

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin (d + 3))
abbrev Sphere (d : ℕ) := UnitSphere (Space d)

variable {d : ℕ}

theorem unit_norm (u : (Sphere d)) : ‖(u : (Space d))‖ = 1 := by
  simpa only [Metric.mem_sphere, dist_zero_right] using u.property

def radialCone (D : Set (Sphere d)) : Set (Space d) := Ioo (0 : ℝ) 1 • (Subtype.val '' D)

noncomputable def radialDirection (x : (Space d)) (hx : 0 < ‖x‖) : (Sphere d) :=
  ⟨‖x‖⁻¹ • x, by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr hx.le), inv_mul_cancel₀ hx.ne']⟩

theorem mem_radialCone (D : Set (Sphere d)) (x : (Space d)) :
    x ∈ radialCone D ↔ ∃ hx : 0 < ‖x‖, ‖x‖ < 1 ∧ radialDirection x hx ∈ D := by
  constructor
  · rintro ⟨r, ⟨hr, hr'⟩, _, ⟨u, hu, rfl⟩, rfl⟩
    have hn : ‖r • (u : (Space d))‖ = r := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, unit_norm, mul_one]
    refine ⟨hn.symm ▸ hr, hn.symm ▸ hr', ?_⟩
    have he : radialDirection (r • (u : (Space d))) (hn.symm ▸ hr) = u := by
      apply Subtype.ext
      change ‖r • (u : (Space d))‖⁻¹ • (r • (u : (Space d))) = u.val
      rw [hn, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
    exact he.symm ▸ hu
  · rintro ⟨hx, hx', hD⟩
    refine ⟨‖x‖, ⟨hx, hx'⟩, _, ⟨radialDirection x hx, hD, rfl⟩, ?_⟩
    change ‖x‖ • (‖x‖⁻¹ • x) = x
    rw [smul_smul, mul_inv_cancel₀ hx.ne', one_smul]

theorem radialCone_inter (D E : Set (Sphere d)) : radialCone (D ∩ E) = radialCone D ∩ radialCone E := by
  ext x
  simp only [Set.mem_inter_iff, mem_radialCone]
  constructor
  · rintro ⟨hx, hl, hd, he⟩
    exact ⟨⟨hx, hl, hd⟩, ⟨hx, hl, he⟩⟩
  · rintro ⟨⟨hx, hl, hd⟩, ⟨_, _, he⟩⟩
    exact ⟨hx, hl, hd, he⟩

def dotCap (u : (Sphere d)) (b : ℝ) : Set (Sphere d) := {z | b ≤ ⟪(u : (Space d)), (z : (Space d))⟫_ℝ}

theorem measurableSet_dotCap (u : (Sphere d)) (b : ℝ) : MeasurableSet (dotCap u b) :=
  (isClosed_le continuous_const (continuous_const.inner continuous_subtypeVal)).measurableSet

theorem mem_dotCapCone (u : (Sphere d)) (b : ℝ) (x : (Space d)) :
    x ∈ radialCone (dotCap u b) ↔ 0 < ‖x‖ ∧ ‖x‖ < 1 ∧ b * ‖x‖ ≤ ⟪(u : (Space d)), x⟫_ℝ := by
  rw [mem_radialCone]
  constructor
  · rintro ⟨hx, hl, hb⟩
    change b ≤ ⟪(u : (Space d)), ‖x‖⁻¹ • x⟫_ℝ at hb
    rw [real_inner_smul_right, ← div_eq_inv_mul] at hb
    exact ⟨hx, hl, (le_div_iff₀ hx).mp hb⟩
  · rintro ⟨hx, hl, hb⟩
    refine ⟨hx, hl, ?_⟩
    change b ≤ ⟪(u : (Space d)), ‖x‖⁻¹ • x⟫_ℝ
    rw [real_inner_smul_right, ← div_eq_inv_mul]
    exact (le_div_iff₀ hx).mpr hb

theorem measurableSet_dotCapCone (u : (Sphere d)) (b : ℝ) : MeasurableSet (radialCone (dotCap u b)) := by
  have he : radialCone (dotCap u b) =
      {x | 0 < ‖x‖ ∧ ‖x‖ < 1 ∧ b * ‖x‖ ≤ ⟪(u : (Space d)), x⟫_ℝ} := Set.ext (mem_dotCapCone u b)
  rw [he]
  have h0 : MeasurableSet {x : (Space d) | 0 < ‖x‖} := (isOpen_lt continuous_const continuous_norm).measurableSet
  have h1 : MeasurableSet {x : (Space d) | ‖x‖ < 1} := (isOpen_lt continuous_norm continuous_const).measurableSet
  have h2 : MeasurableSet {x : (Space d) | b * ‖x‖ ≤ ⟪(u : (Space d)), x⟫_ℝ} := by
    have ha : Continuous (fun x : (Space d) => b * ‖x‖) := continuous_const.mul continuous_norm
    have hb : Continuous (fun x : (Space d) => ⟪(u : (Space d)), x⟫_ℝ) := continuous_const.inner continuous_id
    exact (isClosed_le ha hb).measurableSet
  exact h0.inter (h1.inter h2)

noncomputable def ballMass (d : ℕ) : ℝ := (volume : Measure (Space d)).real (ball 0 1)

theorem ballMass_pos : 0 < ballMass d := by
  exact ENNReal.toReal_pos (ne_of_gt (isOpen_ball.measure_pos volume
    (nonempty_ball.mpr (by norm_num)))) measure_ball_lt_top.ne

noncomputable def sphereSurface (d : ℕ) : Measure (Sphere d) := (volume : Measure (Space d)).toSphere

/-- The unit-sphere surface measure normalized by its total mass. -/
noncomputable def sphereProb (d : ℕ) : Measure (Sphere d) := (sphereSurface d univ)⁻¹ • sphereSurface d

theorem sphereSurface_real_univ : (sphereSurface d).real univ = (d + 3 : ℝ) * ballMass d := by
  simp [sphereSurface, ballMass]

instance sphereProb_isProbability : IsProbabilityMeasure (sphereProb d) := by
  refine ⟨?_⟩
  have hn : sphereSurface d univ ≠ 0 := by
    intro h
    have he : (sphereSurface d).real univ = 0 := by simp [Measure.real, h]
    rw [sphereSurface_real_univ] at he
    exact (mul_pos (by positivity) (ballMass_pos (d := d))).ne' he
  have ht : sphereSurface d univ ≠ ∞ := by
    unfold sphereSurface
    exact measure_ne_top _ _
  exact ENNReal.inv_mul_cancel hn ht

theorem sphereProb_real_eq (D : Set (Sphere d)) (hD : MeasurableSet D) :
    (sphereProb d).real D = (volume : Measure (Space d)).real (radialCone D) / ballMass d := by
  have he : (sphereSurface d).real D = (d + 3 : ℝ) * (volume : Measure (Space d)).real (radialCone D) := by
    unfold sphereSurface radialCone
    simp [Measure.real, (volume : Measure (Space d)).toSphere_apply' hD, ENNReal.toReal_mul,
      ENNReal.toReal_add, ENNReal.natCast_ne_top]
  change ((sphereSurface d univ)⁻¹ * sphereSurface d D).toReal = _
  rw [ENNReal.toReal_mul, ENNReal.toReal_inv]
  change ((sphereSurface d).real univ)⁻¹ * (sphereSurface d).real D = _
  rw [sphereSurface_real_univ, he]
  field_simp [(ballMass_pos (d := d)).ne', show (d + 3 : ℝ) ≠ 0 by positivity]

theorem frame (m n : (Space d)) (hm : ‖m‖ = 1) (hn : ‖n‖ = 1) (hmn : ⟪m, n⟫_ℝ = 0) :
    ∃ b : OrthonormalBasis (Fin (d + 3)) ℝ (Space d), b 0 = m ∧ b 1 = n := by
  classical
  let v (i : Fin (d + 3)) := if i = 0 then m else n
  let s : Set (Fin (d + 3)) := {0, 1}
  have hv : Orthonormal ℝ (s.domRestrict v) := by
    rw [orthonormal_iff_ite]
    intro i j
    have hiCases : i.val = 0 ∨ i.val = 1 := Set.mem_insert_iff.mp i.property
    have hjCases : j.val = 0 ∨ j.val = 1 := Set.mem_insert_iff.mp j.property
    obtain hi | hi := hiCases
    · obtain hj | hj := hjCases
      · have hij : i = j := Subtype.ext (hi.trans hj.symm)
        simp [Set.domRestrict, v, hj, hij, hm]
      · have hij : i ≠ j := by intro h; have := congrArg Subtype.val h; simp [hi, hj] at this
        simp [Set.domRestrict, v, hi, hj, hij, hmn]
    · obtain hj | hj := hjCases
      · have hij : i ≠ j := by intro h; have := congrArg Subtype.val h; simp [hi, hj] at this
        have hnm : ⟪n, m⟫_ℝ = 0 := (real_inner_comm _ _).trans hmn
        simp [Set.domRestrict, v, hi, hj, hij, hnm]
      · have hij : i = j := Subtype.ext (hi.trans hj.symm)
        simp [Set.domRestrict, v, hj, hij, hn]
  obtain ⟨b, hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq (by simp)
  exact ⟨b, by simpa [s, v] using hb 0 (by simp [s]), by simpa [s, v] using hb 1 (by simp [s])⟩

theorem frame_one (u : (Sphere d)) : ∃ b : OrthonormalBasis (Fin (d + 3)) ℝ (Space d), b 0 = (u : (Space d)) := by
  classical
  let v : Fin (d + 3) → (Space d) := fun _ => u
  let s : Set (Fin (d + 3)) := {0}
  have h : Orthonormal ℝ (s.domRestrict v) := by
    rw [orthonormal_iff_ite]
    intro i j
    have hi : i.val = 0 := i.property
    have hj : j.val = 0 := j.property
    have hij : i = j := Subtype.ext (hi.trans hj.symm)
    simp [Set.domRestrict, v, hij]
  obtain ⟨b, hb⟩ := h.exists_orthonormalBasis_extension_of_card_eq (by simp)
  exact ⟨b, hb 0 (by simp [s])⟩

def coords (b : OrthonormalBasis (Fin (d + 3)) ℝ (Space d)) (x : (Space d)) : Fin (d + 3) → ℝ := (b.repr x).ofLp

theorem coords_apply (b : OrthonormalBasis (Fin (d + 3)) ℝ (Space d)) (x : (Space d)) (i : Fin (d + 3)) :
    coords b x i = ⟪b i, x⟫_ℝ := b.repr_apply_apply x i

theorem coords_norm_sq (b : OrthonormalBasis (Fin (d + 3)) ℝ (Space d)) (x : (Space d)) :
    ‖x‖ ^ 2 = ∑ i, (coords b x i) ^ 2 := by
  rw [← b.repr.norm_map x, EuclideanSpace.real_norm_sq_eq]
  rfl

theorem coords_preserving (b : OrthonormalBasis (Fin (d + 3)) ℝ (Space d)) : MeasurePreserving (coords b) :=
  (PiLp.volume_preserving_ofLp _).comp b.measurePreserving_repr

end

end Journal.Lenses.General

#print axioms Journal.Lenses.General.sphereProb_real_eq
#print axioms Journal.Lenses.General.frame

