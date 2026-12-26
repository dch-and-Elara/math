import KernelBound.CapKernel
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Continuity

namespace Journal.CapPacking

open Set Metric MeasureTheory Filter Journal.KernelBound
open scoped Pointwise ENNReal InnerProductSpace Topology

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [InnerProductSpace ℝ E] in
theorem unit_norm (u : UnitSphere E) : ‖(u : E)‖ = 1 := by
  simpa only [Metric.mem_sphere, dist_zero_right] using u.property

def dotCap (u : UnitSphere E) (b : ℝ) : Set (UnitSphere E) :=
  {z | b ≤ ⟪(u : E), (z : E)⟫_ℝ}

def direction (x : E) (hx : 0 < ‖x‖) : UnitSphere E :=
  ⟨‖x‖⁻¹ • x, by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr hx.le), inv_mul_cancel₀ hx.ne']⟩

theorem norm_smul_direction (x : E) (hx : 0 < ‖x‖) : ‖x‖ • (direction x hx : E) = x := by
  change ‖x‖ • (‖x‖⁻¹ • x) = x
  rw [smul_smul, mul_inv_cancel₀ hx.ne', one_smul]

private def cone (D : Set (UnitSphere E)) : Set E := Ioo (0 : ℝ) 1 • (Subtype.val '' D)

private theorem mem_dotCap_cone (u : UnitSphere E) (b : ℝ) (x : E) :
    x ∈ cone (dotCap u b) ↔ 0 < ‖x‖ ∧ ‖x‖ < 1 ∧ b * ‖x‖ ≤ ⟪(u : E), x⟫_ℝ := by
  constructor
  · rintro ⟨r, ⟨hr, hr'⟩, _, ⟨v, hv, rfl⟩, rfl⟩
    change b ≤ ⟪(u : E), (v : E)⟫_ℝ at hv
    have hn : ‖r • (v : E)‖ = r := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, unit_norm, mul_one]
    rw [hn, real_inner_smul_right, mul_comm b r]
    exact ⟨hr, hr', mul_le_mul_of_nonneg_left hv hr.le⟩
  · rintro ⟨hx, hl, hb⟩
    have hv : direction x hx ∈ dotCap u b := by
      change b ≤ ⟪(u : E), ‖x‖⁻¹ • x⟫_ℝ
      rw [real_inner_smul_right, ← div_eq_inv_mul]
      exact (le_div_iff₀ hx).mpr hb
    exact ⟨‖x‖, ⟨hx, hl⟩, _, ⟨direction x hx, hv, rfl⟩, norm_smul_direction x hx⟩

section Measure

variable [MeasurableSpace E] [BorelSpace E]

theorem measurableSet_dotCap (u : UnitSphere E) (b : ℝ) : MeasurableSet (dotCap u b) := by
  apply IsClosed.measurableSet
  exact isClosed_le continuous_const (continuous_const.inner continuous_subtypeVal)

private theorem measurableSet_cone (u : UnitSphere E) (b : ℝ) :
    MeasurableSet (cone (dotCap u b)) := by
  have he : cone (dotCap u b) =
      {x | 0 < ‖x‖ ∧ ‖x‖ < 1 ∧ b * ‖x‖ ≤ ⟪(u : E), x⟫_ℝ} := Set.ext (mem_dotCap_cone u b)
  rw [he]
  have h0 : MeasurableSet {x : E | 0 < ‖x‖} :=
    (isOpen_lt continuous_const continuous_norm).measurableSet
  have h1 : MeasurableSet {x : E | ‖x‖ < 1} :=
    (isOpen_lt continuous_norm continuous_const).measurableSet
  have h2 : MeasurableSet {x : E | b * ‖x‖ ≤ ⟪(u : E), x⟫_ℝ} := by
    have ha : Continuous (fun x : E => b * ‖x‖) := continuous_const.mul continuous_norm
    have hb : Continuous (fun x : E => ⟪(u : E), x⟫_ℝ) := continuous_const.inner continuous_id
    exact (isClosed_le ha hb).measurableSet
  exact h0.inter (h1.inter h2)

/-- The radial Haar surface measure, normalized exactly as in `Lenses`. -/
def sphereProbability (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] : Measure (UnitSphere E) :=
  ((volume : Measure E).toSphere univ)⁻¹ • (volume : Measure E).toSphere

variable [FiniteDimensional ℝ E]

instance [Nontrivial E] : IsProbabilityMeasure (sphereProbability E) := by
  refine ⟨?_⟩
  have hn : (volume : Measure E).toSphere univ ≠ 0 := by
    rw [ne_eq, Measure.measure_univ_eq_zero]
    exact (volume : Measure E).toSphere_ne_zero
  exact ENNReal.inv_mul_cancel hn (measure_ne_top _ _)

private theorem cap_measure_eq_cone (u : UnitSphere E) (b : ℝ) :
    sphereProbability E (dotCap u b) =
      ((volume : Measure E).toSphere univ)⁻¹ *
        (Module.finrank ℝ E : ℝ≥0∞) * (volume : Measure E) (cone (dotCap u b)) := by
  change ((volume : Measure E).toSphere univ)⁻¹ *
    (volume : Measure E).toSphere (dotCap u b) = _
  rw [Measure.toSphere_apply' _ (measurableSet_dotCap u b), mul_assoc]
  rfl

theorem cap_measure_same_center (u v : UnitSphere E) (b : ℝ) :
    sphereProbability E (dotCap u b) = sphereProbability E (dotCap v b) := by
  let R : E ≃ₗᵢ[ℝ] E := (ℝ ∙ ((u : E) - (v : E)))ᗮ.reflection
  have hR : R u.val = v.val := Submodule.reflection_sub ((unit_norm u).trans (unit_norm v).symm)
  have hcones : cone (dotCap u b) = R ⁻¹' cone (dotCap v b) := by
    ext x
    rw [Set.mem_preimage, mem_dotCap_cone, mem_dotCap_cone, R.norm_map]
    rw [← hR, R.inner_map_map]
  have hvol : (volume : Measure E) (R ⁻¹' cone (dotCap v b)) = volume (cone (dotCap v b)) :=
    R.measurePreserving.measure_preimage (measurableSet_cone v b).nullMeasurableSet
  rw [cap_measure_eq_cone, cap_measure_eq_cone, hcones, hvol]

theorem cap_real_same_center (u v : UnitSphere E) (b : ℝ) :
    (sphereProbability E).real (dotCap u b) = (sphereProbability E).real (dotCap v b) :=
  congrArg ENNReal.toReal (cap_measure_same_center u v b)

theorem cap_real_pos [Nontrivial E] (u : UnitSphere E) {b : ℝ} (hb : b < 1) :
    0 < (sphereProbability E).real (dotCap u b) := by
  let U : Set E := {x | 0 < ‖x‖ ∧ ‖x‖ < 1 ∧ b * ‖x‖ < ⟪(u : E), x⟫_ℝ}
  have ho : IsOpen U := by
    have h0 : IsOpen {x : E | 0 < ‖x‖} := isOpen_lt continuous_const continuous_norm
    have h1 : IsOpen {x : E | ‖x‖ < 1} := isOpen_lt continuous_norm continuous_const
    have h2 : IsOpen {x : E | b * ‖x‖ < ⟪(u : E), x⟫_ℝ} := by
      have ha : Continuous (fun x : E => b * ‖x‖) := continuous_const.mul continuous_norm
      have hi : Continuous (fun x : E => ⟪(u : E), x⟫_ℝ) := continuous_const.inner continuous_id
      exact isOpen_lt ha hi
    exact h0.inter (h1.inter h2)
  have hne : U.Nonempty := by
    refine ⟨(1 / 2 : ℝ) • (u : E), ?_⟩
    change 0 < ‖(1 / 2 : ℝ) • (u : E)‖ ∧ ‖(1 / 2 : ℝ) • (u : E)‖ < 1 ∧
      b * ‖(1 / 2 : ℝ) • (u : E)‖ < ⟪(u : E), (1 / 2 : ℝ) • (u : E)⟫_ℝ
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), unit_norm,
      real_inner_smul_right, real_inner_self_eq_norm_sq, unit_norm]
    norm_num
    linarith
  have hcone : U ⊆ cone (dotCap u b) := fun x hx => (mem_dotCap_cone u b x).mpr ⟨hx.1, hx.2.1, hx.2.2.le⟩
  have hc : 0 < (volume : Measure E) (cone (dotCap u b)) :=
    (ho.measure_pos volume hne).trans_le (measure_mono hcone)
  have hn : 0 < Module.finrank ℝ E := Module.finrank_pos
  have hcap : 0 < sphereProbability E (dotCap u b) := by
    rw [cap_measure_eq_cone]
    exact ENNReal.mul_pos
      (ENNReal.mul_pos (ENNReal.inv_pos.mpr (measure_ne_top _ _)).ne' (by exact_mod_cast hn.ne')).ne'
      hc.ne'
  exact ENNReal.toReal_pos hcap.ne' (measure_ne_top _ _)

/-- Closed caps at thresholds `b - η` decrease to the closed cap at `b`. -/
theorem tendsto_cap_area_from_enlargement [Nontrivial E] (u : UnitSphere E) (b : ℝ) :
    Tendsto (fun η : ℝ => (sphereProbability E).real (dotCap u (b - η)))
      (𝓝[Set.Ioi 0] 0) (𝓝 ((sphereProbability E).real (dotCap u b))) := by
  let D (η : ℝ) := dotCap u (b - η)
  let μ := sphereProbability E
  have hD : (⋂ r > 0, D r) = dotCap u b := by
    ext z
    simp only [mem_iInter]
    change (∀ r : ℝ, 0 < r → b - r ≤ ⟪(u : E), (z : E)⟫_ℝ) ↔ b ≤ ⟪(u : E), (z : E)⟫_ℝ
    constructor
    · intro h
      by_contra! hb
      have h' := h ((b - ⟪(u : E), (z : E)⟫_ℝ) / 2) (by linarith)
      linarith
    · intro h r hr
      linarith
  have ht : Tendsto (μ ∘ D) (𝓝[Set.Ioi 0] 0) (𝓝 (μ (⋂ r > 0, D r))) := by
    apply tendsto_measure_biInter_gt
    · exact fun r _ => (measurableSet_dotCap u (b - r)).nullMeasurableSet
    · intro i j _ hij z hz
      change b - i ≤ ⟪(u : E), (z : E)⟫_ℝ at hz
      change b - j ≤ ⟪(u : E), (z : E)⟫_ℝ
      linarith
    · exact ⟨1, zero_lt_one, measure_ne_top _ _⟩
  rw [hD] at ht
  exact (ENNReal.continuousAt_toReal (measure_ne_top μ _)).tendsto.comp ht

end Measure

/-- A representative in an open unit ball on the sphere of radius `a` lies
    in the cap about the direction of the ball center of radius `arcsin (1/a)`. -/
theorem ball_point_in_cap (a : ℝ) (ha : 1 < a) (z : E) (hz : 0 < ‖z‖)
    (u : UnitSphere E) (hu : dist (a • (u : E)) z < 1) :
    u ∈ dotCap (direction z hz) (Real.cos (Real.arcsin (1 / a))) := by
  let r := ‖z‖
  let q := √(a ^ 2 - 1)
  have ha₀ : 0 < a := zero_lt_one.trans ha
  have hq₀ : 0 < a ^ 2 - 1 := by nlinarith [sq_nonneg (a - 1)]
  have hq : q ^ 2 = a ^ 2 - 1 := Real.sq_sqrt hq₀.le
  have hcos : Real.cos (Real.arcsin (1 / a)) = q / a := by
    rw [Real.cos_arcsin]
    apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (div_nonneg (Real.sqrt_nonneg _) ha₀.le)).mp
    have hdiv : 1 / a < 1 := (div_lt_iff₀ ha₀).mpr (by simpa using ha)
    have hp : 0 ≤ 1 - (1 / a) ^ 2 :=
      sub_nonneg.mpr ((sq_le_sq₀ (by positivity) (by norm_num)).mpr hdiv.le |>.trans_eq (by norm_num))
    change (√(1 - (1 / a) ^ 2)) ^ 2 = (q / a) ^ 2
    calc
      _ = q ^ 2 / a ^ 2 := by
        rw [Real.sq_sqrt hp, hq]
        field_simp [ha₀.ne']
      _ = _ := (div_pow q a 2).symm
  have hunit : ‖(u : E)‖ = 1 := unit_norm u
  have hi : ⟪(u : E), z⟫_ℝ = r * ⟪(direction z hz : E), (u : E)⟫_ℝ := by
    conv_lhs => rw [← norm_smul_direction z hz]
    rw [real_inner_smul_right, real_inner_comm, show ‖z‖ = r from rfl]
  have hs := pow_lt_pow_left₀ hu dist_nonneg (by decide : (2 : ℕ) ≠ 0)
  rw [dist_eq_norm, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, abs_of_pos ha₀,
    hunit, mul_one, real_inner_smul_left, hi] at hs
  change Real.cos (Real.arcsin (1 / a)) ≤ ⟪(direction z hz : E), (u : E)⟫_ℝ
  rw [hcos]
  apply (div_le_iff₀ ha₀).mpr
  apply le_of_mul_le_mul_right ?_ (show 0 < r from hz)
  nlinarith [sq_nonneg (q - r), hq]

end
end Journal.CapPacking

#print axioms Journal.CapPacking.cap_measure_same_center
#print axioms Journal.CapPacking.cap_real_pos
#print axioms Journal.CapPacking.tendsto_cap_area_from_enlargement
#print axioms Journal.CapPacking.ball_point_in_cap
