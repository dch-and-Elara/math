import Separation.Geometry

namespace Journal.Gaussian.Separation

open Filter MeasureTheory Set Threshold
open scoped Topology

variable {ι : Type*} {d : ℕ}

/-- The second-moment cost on an event under the true standard Gaussian noise. -/
noncomputable def noiseMoment (H : ℝ) (A : Set (Signal d)) : ℝ :=
  ∫ x in A, H ^ 2 + ‖x‖ ^ 2 ∂sourceLaw d 1

theorem noiseMoment_limit_of_mass (σ z : ℝ) (A : ℝ → Set (Signal d))
    (hA : Tendsto (fun R => R ^ 2 * (sourceLaw d 1).real (A R) / tariff R) atTop (𝓝 0)) :
    Tendsto (fun R => noiseMoment (height σ R z) (A R) / tariff R) atTop (𝓝 0) := by
  have hh := ((plateau_height_limit σ z).pow 2).mul hA
  have hm := hh.add (negligible_noise_moment A hA)
  simp only [mul_zero, zero_add] at hm
  apply hm.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  unfold noiseMoment
  rw [integral_add (integrable_const _) (source_square_integrable d 1).restrict,
    setIntegral_const, smul_eq_mul, add_div]
  have ht : 0 < tariff R := Real.exp_pos _
  field_simp [hR.ne', ht.ne']

theorem noiseMoment_cheapLimit_of_scale (σ z : ℝ) (A : ℝ → Set (Signal d))
    (hA : Tendsto (fun R => noiseMoment (height σ R z) (A R) / tariff R) atTop (𝓝 0)) :
    Tendsto (fun t => noiseMoment (height σ (observationScale t) z) (A (observationScale t)) / t)
      cheapLimit (𝓝 0) := by
  apply (hA.comp observationScale_tendsto).congr'
  have hp : ∀ᶠ t : ℝ in cheapLimit, 0 < t ∧ t < 1 :=
    eventually_cheapLimit_iff.mpr ⟨1, zero_lt_one, fun _ ht ht₁ => ⟨ht, ht₁⟩⟩
  filter_upwards [hp] with t ht
  change noiseMoment (height σ (observationScale t) z) (A (observationScale t)) /
    tariff (observationScale t) = noiseMoment (height σ (observationScale t) z) (A (observationScale t)) / t
  rw [tariff_observationScale ht.1 ht.2.le]

theorem nearerNoise_mass_limit {e : ι → Signal d} {i : ι} {S : Finset ι} {σ : ℝ}
    (hσ : 1 / 2 < σ) (hu : ∀ j, ‖e j‖ = 1) (hpack : noOpenUnitBall e S (signalRadius σ)) (z : ℝ) :
    Tendsto (fun R => R ^ 2 * (sourceLaw d 1).real (nearerNoise e i S (height σ R z)) / tariff R)
      atTop (𝓝 0) := by
  obtain ⟨u, hu₀, hsub⟩ := nearerNoise_subset_skipCut (i := i) hσ hu hpack
  have ha : 0 < signalRadius σ := by linarith [signalRadius_gt_two hσ]
  refine squeeze_zero' (Eventually.of_forall fun R =>
    div_nonneg (mul_nonneg (sq_nonneg R) measureReal_nonneg) (Real.exp_pos _).le) ?_
    (critical_miss_limit hσ z hu₀)
  filter_upwards [(plateau_height_limit σ z).eventually (Ioi_mem_nhds ha),
    eventually_gt_atTop (0 : ℝ)] with R hh hR
  have hH : 0 < height σ R z := (div_pos_iff_of_pos_right hR).mp hh
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (measureReal_mono (hsub z R hH) (measure_ne_top _ _)) (sq_nonneg R)) (Real.exp_pos _).le

theorem nearerNoise_noiseMoment_cheapLimit {e : ι → Signal d} {i : ι} {S : Finset ι} {σ : ℝ}
    (hσ : 1 / 2 < σ) (hu : ∀ j, ‖e j‖ = 1) (hpack : noOpenUnitBall e S (signalRadius σ)) (z : ℝ) :
    Tendsto (fun t => noiseMoment (height σ (observationScale t) z)
      (nearerNoise e i S (height σ (observationScale t) z)) / t) cheapLimit (𝓝 0) := by
  let A : ℝ → Set (Signal d) := fun R => nearerNoise e i S (height σ R z)
  have hm := nearerNoise_mass_limit (i := i) (S := S) hσ hu hpack z
  exact noiseMoment_cheapLimit_of_scale σ z A (noiseMoment_limit_of_mass σ z A hm)

theorem finite_rejection_noiseMoment_limit {e : ι → Signal d} {i : ι} {σ : ℝ}
    (hσ : 1 / 2 < σ) (hu : ∀ j, ‖e j‖ = 1) (z : ℝ) (family : Finset (Finset ι))
    (hpack : ∀ S ∈ family, noOpenUnitBall e S (signalRadius σ)) (B : ℝ → Set (Signal d))
    (hsub : ∀ᶠ R in atTop, B R ⊆ ⋃ S ∈ family, nearerNoise e i S (height σ R z)) :
    Tendsto (fun R => noiseMoment (height σ R z) (B R) / tariff R) atTop (𝓝 0) := by
  apply noiseMoment_limit_of_mass
  exact finite_miss_union (fun S R => nearerNoise e i S (height σ R z)) B hsub
    (fun S hS => nearerNoise_mass_limit hσ hu (hpack S hS) z)

theorem finite_rejection_noiseMoment_cheapLimit {e : ι → Signal d} {i : ι} {σ : ℝ}
    (hσ : 1 / 2 < σ) (hu : ∀ j, ‖e j‖ = 1) (z : ℝ) (family : Finset (Finset ι))
    (hpack : ∀ S ∈ family, noOpenUnitBall e S (signalRadius σ)) (B : ℝ → Set (Signal d))
    (hsub : ∀ᶠ R in atTop, B R ⊆ ⋃ S ∈ family, nearerNoise e i S (height σ R z)) :
    Tendsto (fun t => noiseMoment (height σ (observationScale t) z) (B (observationScale t)) / t)
      cheapLimit (𝓝 0) :=
  noiseMoment_cheapLimit_of_scale σ z B (finite_rejection_noiseMoment_limit hσ hu z family hpack B hsub)

end Journal.Gaussian.Separation
