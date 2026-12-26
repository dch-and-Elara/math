import QuantumWindows.Bounds
import SectorEffort.Reduction

namespace Journal.FineWindows

open Journal.Gaussian Journal.Gaussian.Threshold Journal.QuantumGeometry
open Journal.QuantumScalar Journal.QuantumWindows Journal.SectorEffort Journal.Annulus
open MeasureTheory Set Filter

noncomputable section

variable {d : ℕ} {s ρ σ η ε t ζ : ℝ}

abbrev direction (F : FineSectors d s ρ σ η ε t ζ) (i : F.Index) : Signal d :=
  unitDirection (F.center i)

abbrev height (F : FineSectors d s ρ σ η ε t ζ) (i : F.Index) : ℝ :=
  ‖F.center i‖

/-- The scalar comparison window in the direction of the actual fine-cell center. -/
def window (F : FineSectors d s ρ σ η ε t ζ) (e : ℝ) (i : F.Index) : Set (Signal d) :=
  modeWindow σ e t (direction F i)

def union (F : FineSectors d s ρ σ η ε t ζ) (e : ℝ) : Set (Signal d) :=
  ⋃ i, window F e i

variable (F : FineSectors d s ρ σ η ε t ζ)

theorem direction_norm (i : F.Index) : ‖direction F i‖ = 1 :=
  norm_unitDirection (F.center_norm_pos i)

theorem height_smul_direction (i : F.Index) : height F i • direction F i = F.center i := by
  simp only [height, direction, unitDirection, smul_smul, mul_inv_cancel₀ (F.center_norm_pos i).ne', one_smul]

theorem height_ratio_error_le (i : F.Index) (hR : 0 < observationScale t) (hε : 0 ≤ ε) :
    |height F i / observationScale t - signalRadius σ| ≤ 3 * ε := by
  have h := (F.center_direction i hR hε).2
  rw [dist_radial_point (F.center_norm_pos i)] at h
  have heq : height F i / observationScale t - signalRadius σ =
      (height F i - signalRadius σ * observationScale t) / observationScale t := by
    rw [sub_div, mul_div_cancel_right₀ _ hR.ne']
  rw [heq, abs_div, abs_of_pos hR]
  exact (div_le_iff₀ hR).mpr h

theorem window_measurable (e : ℝ) (i : F.Index) : MeasurableSet (window F e i) :=
  modeWindow_measurable σ e t (direction F i)

theorem union_measurable (e : ℝ) : MeasurableSet (union F e) :=
  MeasurableSet.iUnion (window_measurable F e)

/-- Geometry and real Gaussian mass bounds on the actual finite window family.
The exponent `ξ` is the mass allowance, and `ζ` is the fine-grid exponent. -/
structure FineWindowBounds (F : FineSectors d s ρ σ η ε t ζ) (b ξ e : ℝ) : Prop where
  direction_norm : ∀ i, ‖direction F i‖ = 1
  height_smul_direction : ∀ i, height F i • direction F i = F.center i
  height_ratio_error_le : ∀ i, |height F i / observationScale t - signalRadius σ| ≤ 3 * ε
  window_measurable : ∀ i, MeasurableSet (window F e i)
  union_measurable : MeasurableSet (union F e)
  central : union F e ⊆
    radialAnnulus d (observationScale t) (crossoverSlope σ - b) (crossoverSlope σ + b)
  shifted_norm_le : ∀ i, ∀ y ∈ window F e i, ‖y - F.center i‖ ≤ 2 * observationScale t
  shifted_mass_le : ∀ i, ∀ A : Set (Signal d), MeasurableSet A → A ⊆ window F e i →
    (∫ y in A, (noiseLikelihood (y - F.center i)).toReal ∂volume) ≤ t ^ (1 - ξ)
  central_mass_le : ∀ A : Set (Signal d), MeasurableSet A → A ⊆ union F e →
    (∫ y in A, (noiseLikelihood y).toReal ∂volume) ≤ t * rareMassScale σ t * t ^ (-ξ)
  disjoint : ∀ ⦃i j : F.Index⦄, i.1 ≠ j.1 → Disjoint (window F e i) (window F e j)

/-- Specialize the direction-uniform bounds using the fine cells' retained
representatives and the separation of their scaled sectors. -/
theorem FineWindowBounds.of_windowBounds {b ξ e ε₀ k : ℝ}
    (hW : WindowBounds d σ b s ξ e ε₀ k t) (hε : 0 < ε) (hε₀ : ε ≤ ε₀)
    (hR : 0 < observationScale t) : FineWindowBounds F b ξ e := by
  have hu := FineWindows.direction_norm F
  have hc := FineWindows.height_smul_direction F
  have hh (i : F.Index) := FineWindows.height_ratio_error_le F i hR hε.le
  have hnarrow : union F e ⊆
      radialAnnulus d (observationScale t) (crossoverSlope σ - k) (crossoverSlope σ + k) :=
    iUnion_subset fun i => hW.narrow (direction F i) (hu i)
  refine
    { direction_norm := hu
      height_smul_direction := hc
      height_ratio_error_le := hh
      window_measurable := FineWindows.window_measurable F e
      union_measurable := FineWindows.union_measurable F e
      central := iUnion_subset (fun i => hW.central (direction F i) (hu i))
      shifted_norm_le := ?_
      shifted_mass_le := ?_
      central_mass_le := fun A hA hsub => hW.central_mass_le A hA (hsub.trans hnarrow)
      disjoint := ?_ }
  · intro i y hy
    simpa only [hc i] using hW.shifted_norm_le ε (height F i) (direction F i)
      hε hε₀ (hu i) (hh i) y hy
  · intro i A hA hsub
    simpa only [hc i] using hW.shifted_mass_le ε (height F i) (direction F i)
      hε hε₀ (hu i) (hh i) A hA hsub
  · intro i j hij
    have hsep := sector_centres_dist_lower hR F.sectors hij
      (bin_center_mem_sector (F.bins i.1) i.2) (bin_center_mem_sector (F.bins j.1) j.2)
    refine hW.disjoint ε (height F i) (height F j) (direction F i) (direction F j)
      hε hε₀ (hu i) (hu j) (hh i) (hh j) ?_
    simpa only [hc i, hc j] using hsep

variable {F}

theorem FineWindowBounds.window_shifted_mass_le {b ξ e : ℝ} (h : FineWindowBounds F b ξ e)
    (i : F.Index) :
    (∫ y in window F e i, (noiseLikelihood (y - F.center i)).toReal ∂volume) ≤ t ^ (1 - ξ) :=
  h.shifted_mass_le i _ (h.window_measurable i) Subset.rfl

theorem FineWindowBounds.union_mass_le {b ξ e : ℝ} (h : FineWindowBounds F b ξ e) :
    (∫ y in union F e, (noiseLikelihood y).toReal ∂volume) ≤ t * rareMassScale σ t * t ^ (-ξ) :=
  h.central_mass_le _ h.union_measurable Subset.rfl

/-- Choose common window parameters before the tariff and before the actual
fine sectors are selected. -/
theorem eventually_fineWindowBounds (d : ℕ) {σ b s ξ : ℝ}
    (hσ : 1 / 2 < σ) (hb : 0 < b) (hs : 0 < s) (hξ : 0 < ξ) :
    ∃ e ∈ Ioo (0 : ℝ) b, ∃ ε₀ ∈ Ioo (0 : ℝ) (1 / 8),
      ∀ᶠ t in cheapLimit, ∀ (ρ η ε ζ : ℝ), 0 < ε → ε ≤ ε₀ →
        ∀ F : FineSectors d s ρ σ η ε t ζ, FineWindowBounds F b ξ e := by
  obtain ⟨e, he, ε₀, hε₀, k, _, hW⟩ := eventually_mode_windows d hσ hb hs hξ
  refine ⟨e, he, ε₀, hε₀, ?_⟩
  filter_upwards [hW, observationScale_tendsto.eventually (eventually_gt_atTop (0 : ℝ))]
    with t hW hR
  intro ρ η ε ζ hε hsmall F
  exact FineWindowBounds.of_windowBounds F hW hε hsmall hR

end

end Journal.FineWindows