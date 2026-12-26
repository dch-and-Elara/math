import Lenses.GeneralGeometry

namespace Journal.Lenses.General

noncomputable section

open Set MeasureTheory Journal.KernelBound
open scoped BigOperators InnerProductSpace ENNReal

variable {d : ℕ}

def baseDirection (d : ℕ) : (Sphere d) := ⟨EuclideanSpace.basisFun (Fin (d + 3)) ℝ 0, by simp⟩

def capArea (d : ℕ) (a : ℝ) : ℝ := (sphereProb d).real (dotCap (baseDirection d) a)

private def radius (y : Fin (d + 2) → ℝ) : ℝ := √(∑ i, (y i) ^ 2)
private def slope (a : ℝ) : ℝ := a / √(1 - a ^ 2)

private theorem slope_pos {a : ℝ} (ha : a ∈ Ioo 0 1) : 0 < slope a := by
  exact div_pos ha.1 (Real.sqrt_pos_of_pos (by nlinarith [mul_pos ha.1 (sub_pos.mpr ha.2)]))

private theorem slope_gap {a b : ℝ} (ha : a ∈ Ioo 0 1) (hb : b ∈ Ioo 0 1) (hba : b ≤ a) :
    a - b ≤ slope a - slope b := by
  have hdenb : 0 < √(1 - b ^ 2) := Real.sqrt_pos_of_pos
    (by nlinarith [mul_pos hb.1 (sub_pos.mpr hb.2)])
  have hdena : 0 < √(1 - a ^ 2) := Real.sqrt_pos_of_pos
    (by nlinarith [mul_pos ha.1 (sub_pos.mpr ha.2)])
  have hden : √(1 - a ^ 2) ≤ √(1 - b ^ 2) :=
    Real.sqrt_le_sqrt (by nlinarith [mul_nonneg (sub_nonneg.mpr hba) (add_nonneg ha.1.le hb.1.le)])
  have hden1 : √(1 - b ^ 2) ≤ 1 :=
    (Real.sqrt_le_sqrt (sub_le_self 1 (sq_nonneg b))).trans_eq Real.sqrt_one
  have h1 : a / √(1 - b ^ 2) ≤ slope a := div_le_div_of_nonneg_left ha.1.le hdena hden
  have h2 : a - b ≤ (a - b) / √(1 - b ^ 2) :=
    le_div_iff₀ hdenb |>.mpr (mul_le_of_le_one_right (sub_nonneg.mpr hba) hden1)
  rw [sub_div] at h2
  exact h2.trans (sub_le_sub_right h1 _)

private theorem radius_sq (y : Fin (d + 2) → ℝ) : radius y ^ 2 = ∑ i, (y i) ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg (y i))

private theorem radius_nonneg (y : Fin (d + 2) → ℝ) : 0 ≤ radius y := Real.sqrt_nonneg _

private def rawCap (d : ℕ) (a : ℝ) : Set (Fin (d + 3) → ℝ) :=
  {x | 0 < ‖WithLp.toLp 2 x‖ ∧ ‖WithLp.toLp 2 x‖ < 1 ∧ a * ‖WithLp.toLp 2 x‖ ≤ x 0}

private theorem measurableSet_rawCap (a : ℝ) : MeasurableSet (rawCap d a) := by
  have hn : Continuous (fun x : Fin (d + 3) → ℝ => ‖WithLp.toLp 2 x‖) :=
    (PiLp.continuous_toLp 2 _).norm
  have h0 : MeasurableSet {x : Fin (d + 3) → ℝ | 0 < ‖WithLp.toLp 2 x‖} :=
    (isOpen_lt continuous_const hn).measurableSet
  have h1 : MeasurableSet {x : Fin (d + 3) → ℝ | ‖WithLp.toLp 2 x‖ < 1} :=
    (isOpen_lt hn continuous_const).measurableSet
  have h2 : MeasurableSet {x : Fin (d + 3) → ℝ | a * ‖WithLp.toLp 2 x‖ ≤ x 0} :=
    (isClosed_le (continuous_const.mul hn) (continuous_apply 0)).measurableSet
  exact h0.inter (h1.inter h2)

private theorem volume_capCone_eq (u : (Sphere d)) (a : ℝ) :
    (volume : Measure (Space d)) (radialCone (dotCap u a)) = volume (rawCap d a) := by
  obtain ⟨B, hB⟩ := frame_one u
  have he : radialCone (dotCap u a) = coords B ⁻¹' rawCap d a := by
    ext x
    rw [mem_dotCapCone]
    change _ ↔ 0 < ‖B.repr x‖ ∧ ‖B.repr x‖ < 1 ∧ a * ‖B.repr x‖ ≤ coords B x 0
    rw [B.repr.norm_map, coords_apply, hB]
  rw [he, (coords_preserving B).measure_preimage (measurableSet_rawCap (d := d) a).nullMeasurableSet]

/-- All unit-sphere caps with the same threshold have the same
    normalized area. -/
theorem dotCap_equal_area (u : (Sphere d)) (a : ℝ) : (sphereProb d).real (dotCap u a) = capArea d a := by
  unfold capArea
  rw [sphereProb_real_eq _ (measurableSet_dotCap _ _), sphereProb_real_eq _ (measurableSet_dotCap _ _)]
  simp only [Measure.real, volume_capCone_eq]

theorem capArea_eq_raw (a : ℝ) : capArea d a = (volume : Measure (Fin (d + 3) → ℝ)).real (rawCap d a) / ballMass d := by
  rw [capArea, sphereProb_real_eq _ (measurableSet_dotCap _ _)]
  simp only [Measure.real, volume_capCone_eq]

theorem capArea_mem_Icc (a : ℝ) : capArea d a ∈ Icc (0 : ℝ) 1 := by
  exact ⟨measureReal_nonneg, (measureReal_mono (subset_univ _) (measure_ne_top _ _)).trans_eq probReal_univ⟩

private theorem raw_finite (a : ℝ) : (volume : Measure (Fin (d + 3) → ℝ)) (rawCap d a) ≠ ∞ := by
  have hs : rawCap d a ⊆ (WithLp.toLp 2 : (Fin (d + 3) → ℝ) → (Space d)) ⁻¹' Metric.ball 0 1 := by
    intro x hx
    change dist (WithLp.toLp 2 x : (Space d)) 0 < 1
    rw [dist_zero_right]
    exact hx.2.1
  refine ((measure_mono hs).trans_lt ?_).ne
  rw [(PiLp.volume_preserving_toLp _).measure_preimage Metric.isOpen_ball.measurableSet.nullMeasurableSet]
  exact measure_ball_lt_top

private abbrev splitFirst (d : ℕ) := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 3) => ℝ) (0 : Fin (d + 3))

private theorem splitFirst_tail (x : Fin (d + 3) → ℝ) (i : Fin (d + 2)) : (splitFirst d x).2 i = x i.succ := by
  rfl

private theorem norm_split_sq (x : Fin (d + 3) → ℝ) :
    ‖(WithLp.toLp 2 x : (Space d))‖ ^ 2 = (x 0) ^ 2 + (radius (splitFirst d x).2) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, radius_sq, Fin.sum_univ_succ]
  rfl

private theorem cone_iff_slope {a s R n : ℝ} (ha : a ∈ Ioo 0 1) (hs : 0 ≤ s)
    (hR : 0 ≤ R) (hn : 0 ≤ n) (he : n ^ 2 = s ^ 2 + R ^ 2) : a * n ≤ s ↔ slope a * R ≤ s := by
  have hd : 0 < 1 - a ^ 2 := by nlinarith [mul_pos ha.1 (sub_pos.mpr ha.2)]
  have hp : 0 < √(1 - a ^ 2) := Real.sqrt_pos_of_pos hd
  rw [slope, div_mul_eq_mul_div, div_le_iff₀ hp,
    ← sq_le_sq₀ (mul_nonneg ha.1.le hn) hs,
    ← sq_le_sq₀ (mul_nonneg ha.1.le hR) (mul_nonneg hs hp.le),
    mul_pow, mul_pow, mul_pow, Real.sq_sqrt hd.le, he]
  constructor <;> intro h <;> nlinarith

private def cube (h : ℝ) : Set (Fin (d + 2) → ℝ) := Icc (fun _ => h) (fun _ => 2 * h)

private theorem cube_volume {h : ℝ} (hh : 0 ≤ h) :
    (volume : Measure (Fin (d + 2) → ℝ)) (cube h) = ENNReal.ofReal (h ^ (d + 2)) := by
  rw [cube, Real.volume_Icc_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    show 2 * h - h = h by ring, ENNReal.ofReal_pow hh]

private theorem radius_bounds {y : Fin (d + 2) → ℝ} {h : ℝ} (hh : 0 ≤ h) (hy : y ∈ cube h) :
    h ≤ radius y ∧ radius y ≤ 2 * (d + 2 : ℝ) * h := by
  have hsq := radius_sq y
  have hsqle (i : Fin (d + 2)) : h ^ 2 ≤ (y i) ^ 2 ∧ (y i) ^ 2 ≤ (2 * h) ^ 2 :=
    ⟨(sq_le_sq₀ hh (hh.trans (hy.1 i))).mpr (hy.1 i),
     (sq_le_sq₀ (hh.trans (hy.1 i)) (mul_nonneg (by norm_num) hh)).mpr (hy.2 i)⟩
  constructor
  · apply (sq_le_sq₀ hh (radius_nonneg _)).mp
    rw [hsq]
    exact (hsqle 0).1.trans (Finset.single_le_sum (fun i _ => sq_nonneg (y i)) (Finset.mem_univ 0))
  · apply (sq_le_sq₀ (radius_nonneg _) (mul_nonneg (by positivity) hh)).mp
    rw [hsq]
    have hcard : (d + 2 : ℝ) ≤ (d + 2 : ℝ) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) d]
    calc
      _ ≤ ∑ _i : Fin (d + 2), (2 * h) ^ 2 := Finset.sum_le_sum (fun i _ => (hsqle i).2)
      _ = (d + 2 : ℝ) * (2 * h) ^ 2 := by simp [nsmul_eq_mul]
      _ ≤ (d + 2 : ℝ) ^ 2 * (2 * h) ^ 2 := mul_le_mul_of_nonneg_right hcard (sq_nonneg _)
      _ = _ := by ring

private def slab (a b h : ℝ) : Set (ℝ × (Fin (d + 2) → ℝ)) :=
  {p | p.2 ∈ cube h ∧ slope b * radius p.2 ≤ p.1 ∧ p.1 < slope a * radius p.2}

private theorem slab_meas (a b h : ℝ) : MeasurableSet (slab (d := d) a b h) := by
  have hr : Continuous (fun y : Fin (d + 2) → ℝ => radius y) := by unfold radius; fun_prop
  have h1 : MeasurableSet (Prod.snd ⁻¹' cube h : Set (ℝ × (Fin (d + 2) → ℝ))) :=
    measurable_snd (measurableSet_Icc : MeasurableSet (cube h))
  have h2 := (isClosed_le (continuous_const.mul (hr.comp continuous_snd)) continuous_fst :
    IsClosed {p : ℝ × (Fin (d + 2) → ℝ) | slope b * radius p.2 ≤ p.1}).measurableSet
  have h3 := (isOpen_lt continuous_fst (continuous_const.mul (hr.comp continuous_snd)) :
    IsOpen {p : ℝ × (Fin (d + 2) → ℝ) | p.1 < slope a * radius p.2}).measurableSet
  exact h1.inter (h2.inter h3)

private theorem slab_volume_le {a b h : ℝ} (ha : a ∈ Ioo 0 1) (hb : b ∈ Ioo 0 1) (hba : b ≤ a)
    (hh : 0 < h) : ENNReal.ofReal ((a - b) * h ^ (d + 3)) ≤ volume (slab (d := d) a b h) := by
  rw [Measure.volume_eq_prod, Measure.prod_apply_symm (slab_meas _ _ _)]
  have hc : ENNReal.ofReal ((a - b) * h ^ (d + 3)) =
      ∫⁻ y : Fin (d + 2) → ℝ, (cube h).indicator (fun _ => ENNReal.ofReal ((a - b) * h)) y := by
    have hm : MeasurableSet (cube (d := d) h) := measurableSet_Icc
    rw [lintegral_indicator_const hm, cube_volume hh.le, ← ENNReal.ofReal_mul (mul_nonneg (sub_nonneg.mpr hba) hh.le)]
    congr 1
    rw [show d + 3 = (d + 2) + 1 by omega, pow_succ]
    ring
  rw [hc]
  apply lintegral_mono
  intro y
  by_cases hy : y ∈ cube h
  · rw [Set.indicator_of_mem hy]
    have he : (fun z : ℝ => (z, y)) ⁻¹' slab a b h = Ico (slope b * radius y) (slope a * radius y) := by
      ext z
      change (y ∈ cube h ∧ _ ∧ _) ↔ _
      simp [hy]
    change ENNReal.ofReal ((a - b) * h) ≤ volume ((fun z : ℝ => (z, y)) ⁻¹' slab a b h)
    rw [he, Real.volume_Ico]
    apply ENNReal.ofReal_le_ofReal
    have h1 := mul_le_mul_of_nonneg_right (slope_gap ha hb hba) (radius_nonneg y)
    have h2 := mul_le_mul_of_nonneg_left (radius_bounds hh.le hy).1 (sub_nonneg.mpr hba)
    linarith
  · rw [Set.indicator_of_notMem hy]
    exact bot_le

/-- Uniform linear gain of cap mass under threshold enlargement in any dimension at least three.
    A fixed transverse cube cuts out a slab between the two cone walls. -/
theorem capArea_linear_gain {a : ℝ} (ha : a ∈ Ioo 0 1) :
    ∃ C > 0, ∀ b ∈ Ioo 0 a, C * (a - b) ≤ capArea d b - capArea d a := by
  let m := 2 * (d + 2 : ℝ)
  have hm : 0 < m := by dsimp [m]; positivity
  let h := (4 * m * (1 + slope a))⁻¹
  have ha1 : 0 < 1 + slope a := by linarith [slope_pos ha]
  have hh : 0 < h := inv_pos.mpr (by positivity)
  have hscale : m * h * (1 + slope a) = 1 / 4 := by
    calc
      _ = (4 * m * (1 + slope a))⁻¹ * (4 * m * (1 + slope a)) / 4 := by dsimp [h]; ring
      _ = _ := by rw [inv_mul_cancel₀ (by positivity : 4 * m * (1 + slope a) ≠ 0)]
  refine ⟨h ^ (d + 3) / ballMass d, div_pos (pow_pos hh _) (ballMass_pos (d := d)), ?_⟩
  intro b hb
  have hb' : b ∈ Ioo 0 1 := ⟨hb.1, hb.2.trans ha.2⟩
  have hs : rawCap d a ⊆ rawCap d b := by
    exact fun x hx => ⟨hx.1, hx.2.1, (mul_le_mul_of_nonneg_right hb.2.le (norm_nonneg _)).trans hx.2.2⟩
  have hsub : splitFirst d ⁻¹' slab a b h ⊆ rawCap d b \ rawCap d a := by
    intro x hx
    change (splitFirst d x).2 ∈ cube h ∧ slope b * radius (splitFirst d x).2 ≤ x 0 ∧
      x 0 < slope a * radius (splitFirst d x).2 at hx
    let R := radius (splitFirst d x).2
    let N := ‖(WithLp.toLp 2 x : (Space d))‖
    have hR := radius_bounds hh.le hx.1
    have hR₀ : 0 < R := hh.trans_le hR.1
    have hx₀ : 0 < x 0 := (mul_pos (slope_pos hb') hR₀).trans_le hx.2.1
    have he : N ^ 2 = (x 0) ^ 2 + R ^ 2 := norm_split_sq x
    have hN₀ : 0 < N := by
      by_contra! hn
      have hz : N = 0 := le_antisymm hn (norm_nonneg _)
      rw [hz] at he
      nlinarith
    have hN : N ≤ x 0 + R := by
      apply (sq_le_sq₀ hN₀.le (add_nonneg hx₀.le hR₀.le)).mp
      nlinarith [mul_nonneg hx₀.le hR₀.le]
    have hN1 : N < 1 := by
      have hxr : x 0 < slope a * (m * h) := hx.2.2.trans_le
        (mul_le_mul_of_nonneg_left hR.2 (slope_pos ha).le)
      nlinarith [hN, hR.2, hscale]
    refine ⟨⟨hN₀, hN1, (cone_iff_slope hb' hx₀.le hR₀.le hN₀.le he).mpr hx.2.1⟩, ?_⟩
    exact fun hx' => (not_le_of_gt hx.2.2) ((cone_iff_slope ha hx₀.le hR₀.le hN₀.le he).mp hx'.2.2)
  have hp := (volume_preserving_piFinSuccAbove (fun _ : Fin (d + 3) => ℝ) 0).measure_preimage
    (slab_meas a b h).nullMeasurableSet
  have hM := (slab_volume_le ha hb' hb.2.le hh).trans
    (hp ▸ measure_mono (μ := (volume : Measure (Fin (d + 3) → ℝ))) hsub)
  have hfinite : (volume : Measure (Fin (d + 3) → ℝ)) (rawCap d b \ rawCap d a) ≠ ∞ :=
    ne_top_of_le_ne_top (raw_finite b) (measure_mono sdiff_subset)
  have hMreal := ENNReal.toReal_mono hfinite hM
  rw [ENNReal.toReal_ofReal (mul_nonneg (sub_nonneg.mpr hb.2.le) (pow_nonneg hh.le _))] at hMreal
  have hdiff : (volume : Measure (Fin (d + 3) → ℝ)).real (rawCap d b \ rawCap d a) =
      volume.real (rawCap d b) - volume.real (rawCap d a) :=
    measureReal_sdiff hs (measurableSet_rawCap a) (raw_finite b)
  change (a - b) * h ^ (d + 3) ≤ (volume : Measure (Fin (d + 3) → ℝ)).real (rawCap d b \ rawCap d a) at hMreal
  rw [hdiff] at hMreal
  rw [capArea_eq_raw, capArea_eq_raw, ← sub_div]
  calc
    _ = (a - b) * h ^ (d + 3) / ballMass d := by ring
    _ ≤ _ := div_le_div_of_nonneg_right hMreal (ballMass_pos (d := d)).le

theorem capArea_pos {a : ℝ} (ha : a ∈ Ioo 0 1) : 0 < capArea d a := by
  have hm : (a + 1) / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [ha.1], by linarith [ha.2]⟩
  obtain ⟨C, hC, h⟩ := capArea_linear_gain hm
  have hlt : a < (a + 1) / 2 := by linarith [ha.2]
  exact (mul_pos hC (sub_pos.mpr hlt)).trans_le
    ((h a ⟨ha.1, hlt⟩).trans (sub_le_self _ (capArea_mem_Icc _).1))

end
end Journal.Lenses.General

#print axioms Journal.Lenses.General.dotCap_equal_area
#print axioms Journal.Lenses.General.capArea_linear_gain

