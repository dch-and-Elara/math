import Gaussian.NoiseLaw
import SourceUpper.Tail
import RateBridge.Asymptotics
import Annulus.Reference

namespace Journal.QuantumWindows

open Journal.Gaussian Journal.SourceUpper Journal.RateBridge Journal.Annulus
open MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable section

variable {d : ℕ}

/-- A translated physical density integrated over a Borel set is the standard
Gaussian probability of the translated-back set. -/
theorem shifted_noise_integral_eq (c : Signal d) {A : Set (Signal d)} (hA : MeasurableSet A) :
    (∫ y in A, (noiseLikelihood (y - c)).toReal ∂volume) =
      (sourceLaw d 1).real ((fun n => n + c) ⁻¹' A) := by
  let B : Set (Signal d) := (fun n => n + c) ⁻¹' A
  let f : Signal d → ℝ≥0∞ := B.indicator noiseLikelihood
  have hB : MeasurableSet B := hA.preimage (measurable_id.add_const c)
  have hmeas : Measurable (fun y : Signal d => (noiseLikelihood (y - c)).toReal) :=
    ((noiseLikelihood_measurable d).comp (measurable_id.sub_const c)).ennreal_toReal
  have heq : (∫⁻ y in A, noiseLikelihood (y - c) ∂volume) = ∫⁻ n in B, noiseLikelihood n ∂volume := by
    calc
      _ = ∫⁻ y, f (y - c) ∂volume := by
        rw [← lintegral_indicator hA]
        apply lintegral_congr
        intro y
        have hy : y - c ∈ B ↔ y ∈ A := by simp [B]
        dsimp only [f]
        by_cases h : y ∈ A
        · rw [indicator_of_mem h, indicator_of_mem (hy.2 h)]
        · rw [indicator_of_notMem h, indicator_of_notMem (fun h' => h (hy.1 h'))]
      _ = ∫⁻ n, f n ∂volume := lintegral_sub_right_eq_self (μ := volume) f c
      _ = _ := lintegral_indicator hB _
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (fun _ => ENNReal.toReal_nonneg))
      hmeas.aestronglyMeasurable, Measure.real, physical_noiseLaw, withDensity_apply _ hB]
  simp_rw [ENNReal.ofReal_toReal (show noiseLikelihood (_ - c) ≠ ⊤ from ENNReal.ofReal_ne_top)]
  rw [heq]

/-- The physical Gaussian tail estimate in real-integral form, uniform over
translations and all measurable subsets at the specified distance. -/
theorem eventually_shifted_noise_tail_le (d : ℕ) {M ξ : ℝ}
    (hM : 0 < M) (hξ : 0 < ξ) (hξM : ξ < M ^ 2) :
    ∀ᶠ t in cheapLimit, ∀ (c : Signal d) (A : Set (Signal d)), MeasurableSet A →
      (∀ y ∈ A, M * observationScale t ≤ ‖y - c‖) →
      (∫ y in A, (noiseLikelihood (y - c)).toReal ∂volume) ≤ t ^ ξ := by
  have htphysical : ∀ᶠ t in cheapLimit, 0 < t :=
    eventually_cheapLimit_iff.mpr ⟨1, zero_lt_one, fun _ ht _ => ht⟩
  have htail := eventually_sourceTail_le d (σ := 1) (M := M) (ξ := ξ)
    zero_lt_one hM hξ (by simpa using hξM)
  filter_upwards [htphysical, htail] with t ht htbound
  intro c A hA hnear
  have hsub : (fun n : Signal d => n + c) ⁻¹' A ⊆ sourceTail d M t := by
    intro x hx
    have h := hnear (x + c) hx
    simpa only [sourceTail, Set.mem_ofPred_eq, add_sub_cancel_right] using h
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top ((measure_mono hsub).trans htbound.1)
  rw [shifted_noise_integral_eq c hA, ← ENNReal.toReal_ofReal (Real.rpow_nonneg ht.le ξ)]
  exact h

/-- The narrower annulus pays one central mass bound, even for a union with
arbitrarily many windows. -/
theorem eventually_central_mass_le (d : ℕ) {σ k ζ η : ℝ}
    (hσ : 1 / 2 < σ) (hη : 0 < η) (hηζ : 2 * η ≤ ζ)
    (hk : 0 < crossoverSlope σ - k)
    (hξ : 0 < crossoverSlope σ ^ 2 - η)
    (hgap : crossoverSlope σ ^ 2 - η < (crossoverSlope σ - k) ^ 2) :
    ∀ᶠ t in cheapLimit, ∀ A : Set (Signal d), MeasurableSet A →
      A ⊆ radialAnnulus d (observationScale t) (crossoverSlope σ - k) (crossoverSlope σ + k) →
      (∫ y in A, (noiseLikelihood y).toReal ∂volume) ≤
        t * rareMassScale σ t * t ^ (-ζ) := by
  let c := crossoverSlope σ
  have hphysical : ∀ᶠ t in cheapLimit, 0 < t ∧ t < 1 :=
    eventually_cheapLimit_iff.mpr ⟨1, zero_lt_one, fun _ ht ht' => ⟨ht, ht'⟩⟩
  filter_upwards [hphysical, eventually_shifted_noise_tail_le d hk hξ hgap,
    rareMassScale_eventually_rpow_bounds σ hη] with t ht htail hmass
  intro A hA hsub
  calc
    _ ≤ t ^ (c ^ 2 - η) := by
      simpa only [sub_zero] using
        htail (0 : Signal d) A hA (fun y hy => by simpa only [sub_zero] using (hsub hy).1)
    _ ≤ t ^ (1 + (rareSlope σ ^ 2 + η) + (-ζ)) := by
      apply Real.rpow_le_rpow_of_exponent_ge ht.1 ht.2.le
      dsimp only [c]
      rw [crossover_identity hσ]
      linarith
    _ = t * t ^ (rareSlope σ ^ 2 + η) * t ^ (-ζ) := by
      rw [Real.rpow_add ht.1, Real.rpow_add ht.1, Real.rpow_one]
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmass.1 ht.1.le)
      (Real.rpow_nonneg ht.1.le _)

#print axioms shifted_noise_integral_eq
#print axioms eventually_shifted_noise_tail_le
#print axioms eventually_central_mass_le

end
end Journal.QuantumWindows
