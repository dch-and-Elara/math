import Gaussian.AffineSlope
import Posterior.Density
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow

namespace Journal.Gaussian

open Journal.Posterior Filter
open scoped Topology

set_option maxRecDepth 4096
set_option maxHeartbeats 800000

theorem affineSlope_stationary (σ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    t * (affineSlope σ t - 1) + (1 - gain (affineSlope σ t * σ))^2 * affineSlope σ t = 0 := by
  let a := affineSlope σ t
  have h : IsLocalMin (affineScalar σ t) a :=
    Eventually.of_forall (affineSlope_spec σ ht).2
  have id' : HasDerivAt (fun x : ℝ => x) 1 a := hasDerivAt_id' _
  have hs := id'.pow 2
  have hd := ((id'.const_sub 1).pow 2).const_mul t
  have hv := (hs.const_mul (σ^2)).const_add 1
  have hpos : 0 < 1 + σ^2 * a^2 := by positivity
  have hm := h.hasDerivAt_eq_zero (hd.add (hs.div hv hpos.ne'))
  change t * (a - 1) + (1 - gain (a * σ))^2 * a = 0
  unfold gain variance
  simp only [mul_pow, mul_comm (a ^ 2) (σ ^ 2)]
  norm_num at hm
  field_simp at hm ⊢
  nlinarith only [hm]

theorem affineSlope_error_bound (σ : ℝ) {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) :
    |affineSlope σ t - t| ≤
      (2 * (1 + 4 * σ^2) + 2 * σ^2 * (2 * (1 + 4 * σ^2))^3) * t^2 := by
  let a := affineSlope σ t
  let A := 2 * (1 + 4 * σ^2)
  obtain ⟨h₁,h₂⟩ := affineSlope_linear_bound σ ht
  change 0 ≤ a at h₁
  change a ≤ A*t at h₂
  let b := gain (a * σ)
  have hb : 0 ≤ b := by unfold b gain variance; positivity
  have hb' : b ≤ 1 := by
    unfold b gain variance
    apply (div_le_iff₀ (by positivity)).2
    linarith
  have hb'' : b ≤ a^2 * σ^2 := by
    unfold b gain variance
    rw [mul_pow]
    exact div_le_self (by positivity) (by nlinarith [mul_nonneg (sq_nonneg a) (sq_nonneg σ)])
  have hstat : t * (a-1) + (1-b)^2*a = 0 := affineSlope_stationary σ ht.le
  have hh : |a-t| ≤ t*a + 2*b*a := by
    rw [abs_le]
    constructor
    · nlinarith [mul_nonneg (mul_nonneg hb (sub_nonneg.mpr hb')) h₁, mul_nonneg hb h₁]
    · nlinarith [mul_nonneg (sq_nonneg b) h₁, mul_nonneg ht.le h₁]
  change |a-t| ≤ (A + 2*σ^2*A^3)*t^2
  apply hh.trans
  have hpow : a^3 ≤ A^3 * t^2 := by
    have h0 : 0 ≤ A := by unfold A; positivity
    calc
      _ ≤ (A*t)^3 := pow_le_pow_left₀ h₁ h₂ _
      _ = A^3 * t^2 * t := by ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) ht'
  nlinarith only [mul_le_mul_of_nonneg_left h₂ ht.le, mul_le_mul_of_nonneg_right hb'' h₁,
    mul_le_mul_of_nonneg_left hpow (sq_nonneg σ)]

#print axioms affineSlope_stationary
#print axioms affineSlope_error_bound
end Journal.Gaussian
