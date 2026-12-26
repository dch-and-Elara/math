import RateBridge.Asymptotics

namespace Journal.QuantumCost
open Journal.Gaussian Journal.RateBridge Filter
open scoped Topology
noncomputable section

/-- Combine the three implementation errors with the original reduction
and the scalar comparison, before any limit of policies is taken. -/
theorem settle {ω a δ δ₀ g f U u q A C T E E' X Y Z R L : ℝ}
    (hω : 0 < ω) (hω' : ω ≤ 1) (ha : 0 < a) (ha' : a ≤ 1)
    (hd : 0 ≤ δ₀) (hda : δ₀ ≤ a) (hg : 0 ≤ g) (hga : g ≤ a/2)
    (hf : 1-a/2 ≤ f) (hq : 0 ≤ q) (hC : 0 ≤ C) (hR : 0 ≤ R)
    (h₀ : ω * (A + (1 - min (δ₀ / 2) (1/2)) * C + T) ≤ E + δ₀*q)
    (h₁ : E ≤ E' + δ₀*q)
    (h₂ : E' - ω*(1-a)*L ≤ (1+g)*(U*(1+23*g))*(u*q))
    (h₃ : L ≤ (1+g)*(C+X) + ((1+g)*R + Y))
    (h₄ : f * R ≤ T + Z)
    (hx : X ≤ δ₀*q) (hy : Y ≤ δ₀*q) (hz : Z ≤ δ₀*q)
    (hc : (1+g)*(U*(1+23*g))*u + 5*δ₀ ≤ U*u + δ) :
    ω * A ≤ (U*u + δ)*q := by
  have hb : 0 ≤ 1-a := sub_nonneg.mpr ha'
  have hp : (1-a)*(1+g) ≤ 1-a/2 := by linarith only [hga,mul_nonneg ha.le hg]
  have hp' : (1-a)*(1+g) ≤ 1 - min (δ₀ / 2) (1/2) := by
    linarith only [hp,hda,min_le_left (δ₀/2) (1/2)]
  have hx' : (1-a)*(1+g)*X ≤ δ₀*q :=
    (mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ (1-a)*(1+g))).trans
      (mul_le_of_le_one_left (mul_nonneg hd hq) (by linarith only [hp,ha]))
  have hy' : (1-a)*Y ≤ δ₀*q :=
    (mul_le_mul_of_nonneg_left hy hb).trans
      (mul_le_of_le_one_left (mul_nonneg hd hq) (by linarith only [ha]))
  have hpaid : (1-a)*L ≤ (1 - min (δ₀/2) (1/2))*C + T + 3*(δ₀*q) := by
    linarith only [mul_le_mul_of_nonneg_left h₃ hb, mul_le_mul_of_nonneg_right hp' hC,
      mul_le_mul_of_nonneg_right (hp.trans hf) hR,h₄,hx',hy',hz]
  have hsmall := mul_le_of_le_one_left (show 0 ≤ 3*(δ₀*q) by positivity) hω'
  linarith only [h₀,h₁,h₂,mul_le_mul_of_nonneg_left hpaid hω.le,hsmall,
    mul_le_mul_of_nonneg_right hc hq]

theorem eventually_constants {κ a δ δ₀ : ℝ} (hk : 0 < κ) (ha : 0 < a)
    (hd : 5*δ₀ < δ) (U u : ℝ) :
    ∀ᶠ t in cheapLimit, t^κ ≤ a/2 ∧
      (1+t^κ)*(U*(1+23*t^κ))*u + 5*δ₀ ≤ U*u + δ := by
  have ht : Tendsto (fun t : ℝ => t^κ) cheapLimit (𝓝 0) := by
    simpa using rpow_mul_observationScale_pow_tendsto hk 0
  have hm : Tendsto (fun t : ℝ => (1+t^κ)*(U*(1+23*t^κ))*u+5*δ₀) cheapLimit (𝓝 (U*u+5*δ₀)) := by
    have hc : Continuous (fun x : ℝ => (1+x)*(U*(1+23*x))*u+5*δ₀) := by fun_prop
    simpa only [Function.comp_def,mul_zero,add_zero,mul_one,one_mul] using (hc.tendsto 0).comp ht
  exact (ht.eventually (ge_mem_nhds (half_pos ha))).and
    (hm.eventually (ge_mem_nhds (by linarith only [hd])))

#print axioms settle
#print axioms eventually_constants
end
end Journal.QuantumCost
