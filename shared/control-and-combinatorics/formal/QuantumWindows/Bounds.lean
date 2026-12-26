import QuantumWindows.Geometry
import QuantumWindows.Mass

namespace Journal.QuantumWindows

open Journal.Gaussian Journal.QuantumScalar Journal.Annulus
open MeasureTheory Set Filter

noncomputable section

/-- Bounds on the actual scalar comparison windows for a single tariff.
The narrow annulus and the two mass bounds are uniform in the direction
and in the allowed radial error. -/
structure WindowBounds (d : ℕ) (σ b g ζ e ε₀ k t : ℝ) : Prop where
  narrow : ∀ v : Signal d, ‖v‖ = 1 → modeWindow σ e t v ⊆
    radialAnnulus d (observationScale t) (crossoverSlope σ - k) (crossoverSlope σ + k)
  central : ∀ v : Signal d, ‖v‖ = 1 → modeWindow σ e t v ⊆
    radialAnnulus d (observationScale t) (crossoverSlope σ - b) (crossoverSlope σ + b)
  shifted_norm_le : ∀ (ε H : ℝ) (v : Signal d), 0 < ε → ε ≤ ε₀ → ‖v‖ = 1 →
    |H / observationScale t - signalRadius σ| ≤ 3 * ε →
    ∀ y ∈ modeWindow σ e t v, ‖y - H • v‖ ≤ 2 * observationScale t
  shifted_mass_le : ∀ (ε H : ℝ) (v : Signal d), 0 < ε → ε ≤ ε₀ → ‖v‖ = 1 →
    |H / observationScale t - signalRadius σ| ≤ 3 * ε →
    ∀ A : Set (Signal d), MeasurableSet A → A ⊆ modeWindow σ e t v →
      (∫ y in A, (noiseLikelihood (y - H • v)).toReal ∂volume) ≤ t ^ (1 - ζ)
  disjoint : ∀ (ε H₁ H₂ : ℝ) (v₁ v₂ : Signal d), 0 < ε → ε ≤ ε₀ →
    ‖v₁‖ = 1 → ‖v₂‖ = 1 →
    |H₁ / observationScale t - signalRadius σ| ≤ 3 * ε →
    |H₂ / observationScale t - signalRadius σ| ≤ 3 * ε →
    g * observationScale t ≤ dist (H₁ • v₁) (H₂ • v₂) →
    Disjoint (modeWindow σ e t v₁) (modeWindow σ e t v₂)
  central_mass_le : ∀ A : Set (Signal d), MeasurableSet A →
    A ⊆ radialAnnulus d (observationScale t) (crossoverSlope σ - k) (crossoverSlope σ + k) →
      (∫ y in A, (noiseLikelihood y).toReal ∂volume) ≤ t * rareMassScale σ t * t ^ (-ζ)

variable {d : ℕ} {σ b g ζ e ε₀ k t : ℝ}

theorem WindowBounds.subset_finite_union_mass_le {I : Type*} (h : WindowBounds d σ b g ζ e ε₀ k t)
    (F : Finset I) (v : I → Signal d) (hv : ∀ i ∈ F, ‖v i‖ = 1)
    {A : Set (Signal d)} (hA : MeasurableSet A) (hsub : A ⊆ ⋃ i ∈ F, modeWindow σ e t (v i)) :
    (∫ y in A, (noiseLikelihood y).toReal ∂volume) ≤ t * rareMassScale σ t * t ^ (-ζ) :=
  h.central_mass_le A hA (hsub.trans (iUnion₂_subset fun i hi => h.narrow (v i) (hv i hi)))

theorem WindowBounds.finite_union_mass_le {I : Type*} (h : WindowBounds d σ b g ζ e ε₀ k t)
    (F : Finset I) (v : I → Signal d) (hv : ∀ i ∈ F, ‖v i‖ = 1) :
    (∫ y in ⋃ i ∈ F, modeWindow σ e t (v i), (noiseLikelihood y).toReal ∂volume) ≤
      t * rareMassScale σ t * t ^ (-ζ) :=
  h.subset_finite_union_mass_le F v hv
    (MeasurableSet.biUnion (Finset.countable_toSet F) (fun i _ => modeWindow_measurable σ e t (v i)))
    Subset.rfl

/-- Choose the half-width and a radial tolerance before the tariff, the
directions, the heights, and the finite family of windows. -/
theorem eventually_mode_windows (d : ℕ) {σ b g ζ : ℝ}
    (hσ : 1 / 2 < σ) (hb : 0 < b) (hg : 0 < g) (hζ : 0 < ζ) :
    ∃ e ∈ Ioo (0 : ℝ) b, ∃ ε₀ ∈ Ioo (0 : ℝ) (1 / 8), ∃ k ∈ Ioo (0 : ℝ) b,
      ∀ᶠ t in cheapLimit, WindowBounds d σ b g ζ e ε₀ k t := by
  let c := crossoverSlope σ
  have hc : 1 < c := by dsimp [c, crossoverSlope]; linarith [signalRadius_gt_two hσ]
  let η := min (ζ / 4) (1 / 8)
  have hη : 0 < η := lt_min (by linarith) (by norm_num)
  have hηsmall : η ≤ 1 / 8 := min_le_right _ _
  have hηζ : 2 * η ≤ ζ := by linarith only [min_le_left (ζ / 4) (1 / 8), hζ]
  let k := min (b / 2) (min (g / 8) (η / (8 * c)))
  have hηc : 0 < 8 * c := by linarith
  have hk : 0 < k := lt_min (half_pos hb) (lt_min (by linarith) (div_pos hη hηc))
  have hkb : k < b := (min_le_left _ _).trans_lt (by linarith)
  have hkg : 6 * k < g := by
    have h : k ≤ g / 8 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hkc : k * (8 * c) ≤ η :=
    (le_div_iff₀ hηc).1 ((min_le_right _ _).trans (min_le_right _ _))
  have hkη : 8 * k ≤ η := by
    nlinarith only [hkc, mul_nonneg hk.le (sub_nonneg.mpr hc.le)]
  have hk' : k < 1 / 8 := by linarith only [hkη, hηsmall]
  have hcentralξ : 0 < c ^ 2 - η := by
    nlinarith only [hηsmall, hc, sq_nonneg (c - 1)]
  have hcentralGap : c ^ 2 - η < (c - k) ^ 2 :=
    by nlinarith only [hkc, hη, sq_nonneg k]
  have hshiftGap : 1 - η < (1 - 2 * k) ^ 2 :=
    by nlinarith only [hkη, hη, sq_nonneg k]
  have htc : ∀ᶠ t in cheapLimit, 0 < t ∧ t < 1 :=
    eventually_cheapLimit_iff.mpr ⟨1, zero_lt_one, fun _ ht ht' => ⟨ht, ht'⟩⟩
  have hmc := eventually_central_mass_le d hσ hη hηζ (show 0 < c - k by linarith)
    hcentralξ hcentralGap
  have hms := eventually_shifted_noise_tail_le d (show 0 < 1 - 2 * k by linarith)
    (show 0 < 1 - η by linarith) hshiftGap
  refine ⟨k / 4, ⟨by linarith, by linarith⟩, k / 3, ⟨by linarith, by linarith⟩, k, ⟨hk, hkb⟩, ?_⟩
  filter_upwards [htc, Localization.observationScale_tendsto_atTop.eventually
    (eventually_gt_atTop (0 : ℝ)), eventually_modeWindow_close d σ hk, hmc, hms]
    with t ht hR hclose hmc hms
  have hnarrow (v : Signal d) (hv : ‖v‖ = 1) :
      modeWindow σ (k / 4) t v ⊆ radialAnnulus d (observationScale t) (c - k) (c + k) :=
    fun y hy => radialAnnulus_of_close (zero_lt_one.trans hc).le hR.le hv (hclose v hv y hy)
  refine ⟨hnarrow, ?_, ?_, ?_, ?_, hmc⟩
  · intro v hv
    exact (hnarrow v hv).trans (radialAnnulus_mono_width d _ c hR.le hkb.le)
  · intro ε H v _ hε hv hH y hy
    have h := (shifted_radius_of_close hR (show 3 * ε ≤ k by linarith)
      hv hH (hclose v hv y hy)).2
    exact h.trans (mul_le_mul_of_nonneg_right (show 1 + 2 * k ≤ 2 by linarith) hR.le)
  · intro ε H v _ hε hv hH A hA hsub
    have h := hms (H • v) A hA fun y hy =>
      (shifted_radius_of_close hR (show 3 * ε ≤ k by linarith) hv hH (hclose v hv y (hsub hy))).1
    exact h.trans (Real.rpow_le_rpow_of_exponent_ge ht.1 ht.2.le (by linarith))
  · intro ε H₁ H₂ v₁ v₂ _ hε hv₁ hv₂ hH₁ hH₂ hsep
    exact modeWindows_disjoint_of_close hσ hR (show 3 * ε ≤ k by linarith) hkg
      hv₁ hv₂ hH₁ hH₂ hsep hclose

#print axioms eventually_mode_windows
#print axioms WindowBounds.subset_finite_union_mass_le
#print axioms WindowBounds.finite_union_mass_le

end
end Journal.QuantumWindows
