
import Gaussian.CodeCardinality
import Gaussian.FourDimensionalCode

namespace Journal.Gaussian

theorem ClosedCode.scale {d n : ℕ} {r a sep : ℝ} {f : Fin n → EuclideanSpace ℝ (Fin d)}
    (h : ClosedCode (Metric.sphere 0 r) sep f) (ha : 0 ≤ a) :
    ClosedCode (Metric.sphere 0 (a * r)) (a * sep) (fun i => a • f i) := by
  refine ⟨?_, ?_⟩
  · intro i
    have hi := h.1 i
    rw [Metric.mem_sphere, dist_zero_right] at hi ⊢
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha, hi]
  · intro i j hij
    simp only [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg ha]
    exact mul_le_mul_of_nonneg_left (by simpa only [dist_eq_norm] using h.2 hij) ha

/-- The physical-radius spherical count in Theorem C is locally 24 for all
sufficiently large fixed source scales, conditional on the exact geometric
no-25 statement at chord one. -/
theorem physical_sphericalCodeNumber_four_of_no_twenty_five
    (h25 : ¬ ∃ code : Fin 25 → EuclideanSpace ℝ (Fin 4),
      ClosedCode (Metric.sphere 0 1) 1 code) :
    ∃ σ₀ > (1 : ℝ) / 2, ∀ σ > σ₀, sphericalCodeNumber 4 (signalRadius σ) = 24 := by
  obtain ⟨σ₀, hσ₀, hnear⟩ := four_dimensional_code_stability_of_no_twenty_five h25
  refine ⟨σ₀, hσ₀, fun σ hσ => ?_⟩
  let a := signalRadius σ
  have ha : 0 < a := lt_trans (by norm_num) (signalRadius_gt_two (by linarith))
  obtain ⟨⟨f, hf⟩, hno⟩ := hnear σ hσ
  obtain ⟨⟨g, hg⟩, hupper⟩ := sphericalCodeNumber_spec 4 a
  have hf' := hf.scale ha.le
  have hlower : 24 ≤ sphericalCodeNumber 4 a := hupper (by
    simpa [a, mul_div_cancel₀, ha.ne'] using hf')
  refine le_antisymm ?_ hlower
  by_contra! hn
  change 24 < sphericalCodeNumber 4 a at hn
  let e := Fin.castLE (show 25 ≤ sphericalCodeNumber 4 a by omega)
  have hg' : ClosedCode (Metric.sphere 0 a) 2 (fun i => g (e i)) :=
    ⟨fun i => hg.1 (e i), by intro i j hij; exact hg.2 (fun h => hij (Fin.castLE_injective _ h))⟩
  have hscaled := hg'.scale (inv_nonneg.mpr ha.le)
  apply hno
  refine ⟨fun i => a⁻¹ • g (e i), ?_⟩
  simpa [inv_mul_cancel₀ ha.ne', div_eq_mul_inv, mul_comm (a⁻¹) 2] using hscaled

#print axioms ClosedCode.scale
#print axioms physical_sphericalCodeNumber_four_of_no_twenty_five

end Journal.Gaussian
