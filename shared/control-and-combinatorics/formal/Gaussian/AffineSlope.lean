import Gaussian.RareParameters
import Mathlib.Topology.Order.Compact

namespace Journal.Gaussian
open Filter Set
open scoped Topology

/-- Scalar cost per unit of source variance after minimizing over the affine
decoder for the scalar slope x. -/
noncomputable def affineScalar (σ t x : ℝ) : ℝ :=
  t * (1 - x) ^ 2 + x ^ 2 / (1 + σ ^ 2 * x ^ 2)

theorem affineScalar_has_minimum (σ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ∃ x ∈ Icc (0 : ℝ) 2, ∀ y, affineScalar σ t x ≤ affineScalar σ t y := by
  have hcont : Continuous (affineScalar σ t) := by
    unfold affineScalar
    fun_prop (disch := intro x; positivity)
  obtain ⟨x,hx,hmin⟩ := isCompact_Icc.exists_isMinOn
    (show (Icc (0 : ℝ) 2).Nonempty from ⟨0,by constructor <;> norm_num⟩) hcont.continuousOn
  refine ⟨x,hx,fun y => ?_⟩
  by_cases hy : y ∈ Icc (0 : ℝ) 2
  · exact hmin hy
  have hsq : 1 ≤ (1-y)^2 := by
    simp only [mem_Icc,not_and_or,not_le] at hy
    rcases hy with h|h <;> nlinarith
  have h0 : affineScalar σ t 0 ≤ affineScalar σ t y := by
    simp only [affineScalar,sub_zero, one_pow,mul_one,ne_eq,OfNat.ofNat_ne_zero,
      not_false_eq_true,zero_pow,mul_zero,add_zero,zero_div]
    exact le_add_of_le_of_nonneg (le_mul_of_one_le_right ht hsq) (by positivity)
  exact le_trans (hmin (show (0 : ℝ) ∈ Icc (0 : ℝ) 2 by constructor <;> norm_num)) h0

noncomputable def affineSlope (σ t : ℝ) : ℝ :=
  if h : 0 ≤ t then Classical.choose (affineScalar_has_minimum σ h) else 0

theorem affineSlope_spec (σ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    affineSlope σ t ∈ Icc (0 : ℝ) 2 ∧
    ∀ y, affineScalar σ t (affineSlope σ t) ≤ affineScalar σ t y := by
  rw [affineSlope, dite_eq_left ht]
  exact Classical.choose_spec (affineScalar_has_minimum σ ht)

theorem affineSlope_linear_bound (σ : ℝ) {t : ℝ} (ht : 0 < t) :
    0 ≤ affineSlope σ t ∧ affineSlope σ t ≤ 2 * (1 + 4 * σ^2) * t := by
  obtain ⟨⟨hx0,hx2⟩,hm⟩ := affineSlope_spec σ ht.le
  refine ⟨hx0,?_⟩
  let x := affineSlope σ t
  by_cases h : 0 < x
  · have h1 : x ^ 2 / (1 + σ^2 * x^2) ≤ 2 * t * x := by
      have hi := hm 0
      change affineScalar σ t x ≤ _ at hi
      simp only [affineScalar] at hi
      have h0 : (0 : ℝ)^2 / (1 + σ^2 * 0^2) = 0 := by norm_num
      rw [h0] at hi
      nlinarith [mul_nonneg ht.le (sq_nonneg x)]
    have h2 : x ^ 2 ≤ 2 * t * x * (1 + σ^2 * x^2) := (div_le_iff₀ (by positivity)).mp h1
    have h3 : 1 + σ^2 * x^2 ≤ 1 + 4 * σ^2 := by
      have hx4 : x^2 ≤ 4 := by change x ≤ 2 at hx2; nlinarith
      nlinarith [mul_le_mul_of_nonneg_left hx4 (sq_nonneg σ)]
    apply le_of_mul_le_mul_right _ h
    change x * x ≤ _
    nlinarith only [h2, mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 2 * t * x)]
  · exact (not_lt.mp h).trans (by positivity)

private theorem quadratic_discrepancy (σ t x : ℝ) :
    (x-t)^2 ≤ affineScalar σ t x - t + t^2 + σ^2 * x^4 - t*x^2 := by
  have hp : 0 < 1 + σ^2*x^2 := by positivity
  have he : 0 ≤ σ^4*x^6 / (1 + σ^2*x^2) := by positivity
  have hh : x^2 = x^2 / (1+σ^2*x^2) + σ^2*x^4 - σ^4*x^6 / (1+σ^2*x^2) := by
    field_simp
    ring
  unfold affineScalar
  linarith

theorem affineSlope_ratio_bound (σ : ℝ) {t : ℝ} (ht : 0 < t) :
    (affineSlope σ t / t - 1)^2 ≤ t + σ^2 * (2 * (1 + 4 * σ^2))^4 * t^2 := by
  let x := affineSlope σ t
  have hm : affineScalar σ t x ≤ affineScalar σ t t := (affineSlope_spec σ ht.le).2 t
  have hmax : affineScalar σ t t ≤ t * (1-t)^2 + t^2 := by
    apply add_le_add le_rfl
    exact div_le_self (sq_nonneg _) (by simp; positivity)
  obtain ⟨h0,hub⟩ := affineSlope_linear_bound σ ht
  let C := 2 * (1 + 4 * σ^2)
  have hh : x^4 ≤ (C*t)^4 := pow_le_pow_left₀ h0 hub 4
  rw [div_sub_one ht.ne', div_pow, div_le_iff₀ (sq_pos_of_pos ht)]
  change (x-t)^2 ≤ (t + σ^2 * C^4 * t^2) * t^2
  nlinarith only [quadratic_discrepancy σ t x, hm, hmax,
    mul_nonneg ht.le (sq_nonneg x), mul_le_mul_of_nonneg_left hh (sq_nonneg σ)]

theorem affineSlope_limit (σ : ℝ) :
    Tendsto (fun t => affineSlope σ t / t) cheapLimit (𝓝 1) := by
  have ht : Tendsto (fun t : ℝ => t) cheapLimit (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hz : Tendsto (fun t => t + σ^2 * (2 * (1 + 4 * σ^2))^4 * t^2) cheapLimit (𝓝 0) := by
    simpa using ht.add ((ht.pow 2).const_mul (σ^2 * (2 * (1 + 4 * σ^2))^4))
  have hh : Tendsto (fun t => (affineSlope σ t / t - 1)^2) cheapLimit (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun _ => sq_nonneg _) (eventually_cheapLimit_iff.mpr
      ⟨1,zero_lt_one,fun _ hp _ => affineSlope_ratio_bound σ hp⟩) hz
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hs := hh.sqrt
  simpa only [Real.sqrt_zero, Real.sqrt_sq_eq_abs, Real.norm_eq_abs] using hs

#print axioms affineSlope_limit
end Journal.Gaussian

