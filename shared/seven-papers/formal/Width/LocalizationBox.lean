import Width.Algebraic
import Width.LocalReturn
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Tactic.Linarith

open Set Filter MeasureTheory
open scoped Topology

namespace Width

variable {I Ω : Type*} [Fintype I] [MeasurableSpace Ω]

/-- A sufficiently small multiplicative box lies in any given neighborhood,
    even when the center vanishes at some coordinates. -/
theorem outer_box_in_nhds {p : I → ℝ} (hp : ∀ i, 0 ≤ p i)
    {U : Set (I → ℝ)} (hU : U ∈ 𝓝 p) :
    ∃ e : ℝ, 0 < e ∧ e ≤ 1/8 ∧ coneBox p (3*e) ⊆ U := by
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp hU
  let e := min (1/8 : ℝ) (r / (6*(‖p‖+1)))
  have hden : 0 < 6*(‖p‖+1) := by positivity
  have he : 0 < e := lt_min (by norm_num) (div_pos hr hden)
  refine ⟨e,he,min_le_left _ _,fun x hx => hball ?_⟩
  have heb : e * (6*(‖p‖+1)) ≤ r := (le_div_iff₀ hden).mp (min_le_right _ _)
  rw [Metric.mem_ball, dist_eq_norm]
  apply lt_of_le_of_lt _ (show r/2 < r by linarith)
  apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ r/2)).mpr
  intro i
  have hi : p i ≤ ‖p‖ := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hp i)] using norm_le_pi_norm p i
  have hm : 3*e*p i ≤ r/2 := by
    have hh := mul_le_mul_of_nonneg_left hi (show 0 ≤ 3*e by positivity)
    nlinarith
  rw [Pi.sub_apply, Real.norm_eq_abs, abs_le]
  exact ⟨by linarith [(hx i).1], by linarith [(hx i).2]⟩

/-- On a common coordinate support, a small inner box contains a
    relatively open neighborhood of the center. -/
theorem box_positive_event (μ : Measure Ω) (x : Ω → I → ℝ) (hmx : Measurable x)
    (E : Set Ω) (hE : MeasurableSet E) (J : Finset I) (p : I → ℝ)
    (hp : p ∈ (Measure.map x (μ.restrict E)).support)
    (hpJ : ∀ i ∈ J, 0 < p i) (hpZ : ∀ i ∉ J, p i = 0)
    (hxZ : ∀ z ∈ E, ∀ i ∉ J, x z i = 0) (e : ℝ) (he : 0 < e) :
    ∃ W ⊆ E, MeasurableSet W ∧ μ W ≠ 0 ∧ ∀ z ∈ W, x z ∈ coneBox p e := by
  let U : Set (I → ℝ) := ⋂ i ∈ J, {y | |y i - p i| < e*p i}
  have hU : IsOpen U := isOpen_biInter_finset (fun i _ =>
    isOpen_lt ((continuous_apply i).sub continuous_const).abs continuous_const)
  have hpU : p ∈ U := by
    simp only [U, mem_iInter, mem_setOf_eq, sub_self, abs_zero]
    exact fun i hi => mul_pos he (hpJ i hi)
  have hmass := (Measure.mem_support_iff_forall p).mp hp U (hU.mem_nhds hpU)
  rw [Measure.map_apply hmx hU.measurableSet, Measure.restrict_apply (hU.measurableSet.preimage hmx)] at hmass
  refine ⟨x ⁻¹' U ∩ E,inter_subset_right,(hU.measurableSet.preimage hmx).inter hE,hmass.ne',?_⟩
  intro z hz i
  by_cases hi : i ∈ J
  · have h : |x z i - p i| < e*p i := mem_iInter₂.mp hz.1 i hi
    obtain ⟨h₁,h₂⟩ := abs_lt.mp h
    constructor <;> nlinarith
  · simp [hpZ i hi,hxZ z hz.2 i hi]

end Width
