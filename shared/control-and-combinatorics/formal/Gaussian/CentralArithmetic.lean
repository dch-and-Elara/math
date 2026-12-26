import Gaussian.CentralScale

namespace Journal.Gaussian
open Filter MeasureTheory Set Comparison Coarse Posterior Threshold
open scoped Topology ENNReal
set_option maxHeartbeats 900000
set_option maxRecDepth 4096

noncomputable def centralErrorFactor (K B M A L : ℝ) :=
  (B+M)^2*K + L*K + L*A*M^2

theorem central_arithmetic {q R K t W b e m T δ A L B M ξ : ℝ}
    (ht : 0 < t) (hK : 0 < K) (hL : 0 ≤ L) (ha : 0 ≤ A)
    (hW : 0 ≤ W) (hW' : W ≤ t^ξ) (hm : m ≤ K*q*R^6)
    (he : e ≤ K*q*R^2) (hb : b^2 ≤ A*t^4) (hq : 0 ≤ q)
    (h1 : t^ξ*(q*R^8) ≤ δ*T)
    (h2 : t^ξ*(q*R^2) ≤ δ*T)
    (h3 : t^ξ*(t^4*R^2) ≤ δ*T) :
    W*((B*R+M*R)^2*m+L*(e+b^2*(M*R)^2)) ≤ centralErrorFactor K B M A L * (δ*T) := by
  calc
    _ ≤ W*((B*R+M*R)^2*(K*q*R^6)+L*(K*q*R^2+(A*t^4)*(M*R)^2)) := by gcongr
    _ ≤ t^ξ*((B*R+M*R)^2*(K*q*R^6)+L*(K*q*R^2+(A*t^4)*(M*R)^2)) :=
      mul_le_mul_of_nonneg_right hW' (by positivity)
    _ = (B+M)^2*K*(t^ξ*(q*R^8)) + L*K*(t^ξ*(q*R^2)) + L*A*M^2*(t^ξ*(t^4*R^2)) := by ring
    _ ≤ _ := by
      unfold centralErrorFactor
      rw [add_mul _ _ (δ*T),add_mul _ _ (δ*T)]
      exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left h1 (by positivity))
        (mul_le_mul_of_nonneg_left h2 (by positivity))) (mul_le_mul_of_nonneg_left h3 (by positivity))

theorem central_factor_limit (M : ℝ) :
    Tendsto (fun t => (1-t^(1/4:ℝ)) * Window.likelihoodFactor (M*observationScale t)
      (2 * (observationScale t^2)⁻¹)) cheapLimit (𝓝 1) := by
  have ht : Tendsto (fun t : ℝ => t) cheapLimit (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have h := ht.rpow_const (p := (1/4 : ℝ)) (Or.inr (by norm_num))
  rw [Real.zero_rpow (by norm_num : (1/4:ℝ) ≠ 0)] at h
  have hR := observationScale_tendsto.inv_tendsto_atTop
  have h1 := hR.const_mul (2*M)
  have h2 := (((hR.pow 2).const_mul 2).pow 2).div_const 2
  have he := (h.const_sub 1).mul (Real.continuous_exp.continuousAt.tendsto.comp (h1.add h2).neg)
  simp only [mul_zero,sub_zero,zero_pow (by decide : 2 ≠ 0),zero_div,add_zero,neg_zero,
    Real.exp_zero,mul_one] at he
  apply he.congr'
  filter_upwards [observationScale_tendsto.eventually (eventually_gt_atTop (0:ℝ))] with t ht
  simp only [Window.likelihoodFactor,inv_pow,Pi.inv_apply,Function.comp_apply]
  rw [show M*observationScale t*(2*(observationScale t^2)⁻¹) =
    2*M*(observationScale t)⁻¹ by field_simp]

theorem central_factor_eventually (M : ℝ) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ t in cheapLimit,
      1 - δ ≤ (1-t^(1/4:ℝ)) *
        (Window.likelihoodFactor (M*observationScale t) (2 * (observationScale t^2)⁻¹) / (1+δ)) := by
  have hd' : (1-δ)*(1+δ) < 1 := by nlinarith [sq_pos_of_pos hd]
  filter_upwards [(tendsto_order.mp (central_factor_limit M)).1 _ hd'] with t ht
  rw [← mul_div_assoc]
  exact (le_div_iff₀ (by positivity)).mpr ht.le

#print axioms central_factor_eventually
end Journal.Gaussian
