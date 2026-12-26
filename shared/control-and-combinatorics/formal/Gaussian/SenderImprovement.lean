import Gaussian.TrimEffort

namespace Journal.Gaussian
open Filter Threshold MeasureTheory
open scoped Topology

variable {d : ℕ} {σ : ℝ}

noncomputable def senderImprovement (σ α : ℝ) (v : Signal d) (s : Set (Signal d)) :=
  ∫ x in s, ‖α • x - x‖ ^ 2 - ‖v - x‖ ^ 2 ∂sourceLaw d σ

theorem senderImprovement_identity (σ α : ℝ) (v : Signal d) (s : Set (Signal d)) :
    senderImprovement σ α v s =
      (∫ x in s, zeroGain v x ∂sourceLaw d σ) +
      (α * (α - 2)) * (∫ x in s, ‖x‖ ^ 2 ∂sourceLaw d σ) := by
  rw [← integral_const_mul, ← integral_add (zeroGain_integrable σ v).restrict
    ((source_square_integrable d σ).restrict.const_mul _)]
  unfold senderImprovement
  apply integral_congr_ae
  filter_upwards with x
  rw [show α • x - x = (α - 1) • x by rw [sub_smul, one_smul], norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, zeroGain]
  ring

theorem tariff_zero : Tendsto tariff atTop (𝓝 0) := by
  have ht := Real.tendsto_exp_neg_atTop_nhds_zero.comp
    ((tendsto_pow_atTop (by decide : 2 ≠ 0)).const_mul_atTop (by norm_num : (0 : ℝ) < 1/2))
  apply ht.congr
  intro R
  change Real.exp _ = _
  rw [tariff]
  congr 1
  ring

/-- Event selection and the original effort functional, including the
affine encoder on the reference branch. Any slope asymptotic to t works. -/
theorem senderImprovement_limit {ι : Type} [Fintype ι] [LinearOrder ι]
    (e : ι → Signal d) (m : ι → ℝ) (hs : 1/2 < σ)
    (he : ∀ i, ‖e i‖ = 1) (hi : Function.Injective e)
    (i : ι) (hm : 0 < m i) (z : ℝ) {α : ℝ → ℝ}
    (hα : Tendsto (fun t => α t / t) cheapLimit (𝓝 1)) :
    Tendsto (fun t => senderImprovement σ (α t) (height σ (observationScale t) z • e i)
      (assigned e σ m (observationScale t) i) / rareMassScale σ t) cheapLimit
      (𝓝 (signalRadius σ * m i * (effortCoefficient σ * (1 - Real.log (rareSlope σ * m i)) - z))) := by
  have ht : Tendsto tariff atTop cheapLimit :=
    tendsto_nhdsWithin_iff.mpr ⟨tariff_zero, Eventually.of_forall (fun _ => Real.exp_pos _)⟩
  have har : Tendsto (fun R => α (tariff R) / tariff R) atTop (𝓝 1) := hα.comp ht
  have h0 : Tendsto (fun R => α (tariff R)) atTop (𝓝 0) := by
    have h := har.mul tariff_zero
    rw [mul_zero] at h
    apply h.congr
    exact fun R => div_mul_cancel₀ _ (Real.exp_pos _).ne'
  have hz := affine_source_moment (fun R => assigned e σ m R i) (assigned_mass_limit e m hs he hi i hm)
  have h := ((assigned_zeroGain_limit e m hs he hi i hm z).add
    ((har.mul (h0.sub_const 2)).mul hz))
  rw [mul_zero, add_zero] at h
  apply (h.comp observationScale_tendsto).congr'
  apply eventually_cheapLimit_iff.mpr
  refine ⟨1, zero_lt_one, ?_⟩
  intro t hp ht1
  simp only [Function.comp_apply, tariff_observationScale hp ht1.le, sourceMass_eq,
    senderImprovement_identity, add_div]
  field_simp

#print axioms senderImprovement_limit
end Journal.Gaussian

