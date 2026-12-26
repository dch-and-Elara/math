import Window.Physical

namespace Journal.WindowSeparation

open Gaussian Gaussian.Threshold Window Filter MeasureTheory Set
open scoped Topology

set_option maxHeartbeats 900000

variable {d : ℕ}

/-- The physical window at crossover location Y₀, with width εR and
transverse radius log R. -/
noncomputable def scaledWindow (σ ε R : ℝ) (u : Signal d) : Set (Signal d) :=
  crossoverWindow u (observationLevel σ R) (ε * R) (Real.log R)

def annulus (d : ℕ) (c ρ R : ℝ) : Set (Signal d) :=
  {y | (c - ρ) * R ≤ ‖y‖ ∧ ‖y‖ ≤ (c + ρ) * R}

theorem annulus_measurable (d : ℕ) (c ρ R : ℝ) :
    MeasurableSet (annulus d c ρ R) :=
  (measurableSet_le measurable_const measurable_id.norm).inter
    (measurableSet_le measurable_id.norm measurable_const)

/-- The entire window lies in a ball about the leading center, uniformly
over all unit directions. -/
theorem scaledWindow_eventually_near (d : ℕ) (σ : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε > (0 : ℝ), ∀ᶠ R in atTop,
      ∀ (u : Signal d), ‖u‖ = 1 → ∀ y ∈ scaledWindow σ ε R u,
        ‖y - (crossoverSlope σ * R) • u‖ ≤ δ * R := by
  let ε := δ / 2
  let K := |signalRadius σ| + 1
  refine ⟨ε, half_pos hδ, ?_⟩
  have h := log_div_tendsto.const_mul K
  rw [mul_zero] at h
  filter_upwards [eventually_ge_atTop (1 : ℝ), h.eventually (Iio_mem_nhds (half_pos hδ))]
    with R hR hsmall u hu y hy
  have hR₀ : 0 < R := zero_lt_one.trans_le hR
  have hl : 0 ≤ Real.log R := Real.log_nonneg hR
  have h₁ : K * (Real.log R / R) < δ / 2 := hsmall
  have h₂ : K * Real.log R ≤ δ / 2 * R := by
    rw [← mul_div_assoc] at h₁
    exact ((div_lt_iff₀ hR₀).mp h₁).le
  have hloc : observationLevel σ R - crossoverSlope σ * R = signalRadius σ * Real.log R / R := by
    unfold observationLevel
    ring
  have herror : |observationLevel σ R - crossoverSlope σ * R| ≤ |signalRadius σ| * Real.log R := by
    rw [hloc, abs_div, abs_mul, abs_of_nonneg hl, abs_of_pos hR₀]
    exact div_le_self (mul_nonneg (abs_nonneg _) hl) hR
  have hdist := crossoverWindow_distance hu hy (crossoverSlope σ * R)
  change ‖y - (crossoverSlope σ * R) • u‖ ≤ |observationLevel σ R - crossoverSlope σ * R| +
    ε * R + Real.log R at hdist
  dsimp [K] at h₂
  dsimp [ε] at hdist
  linarith only [hdist, h₂, herror]

private theorem near_mem_annulus {c δ ρ R : ℝ} (hc : 0 ≤ c) (hR : 0 ≤ R) (hδ : δ ≤ ρ)
    {u y : Signal d} (hu : ‖u‖ = 1) (hy : ‖y - (c * R) • u‖ ≤ δ * R) :
    y ∈ annulus d c ρ R := by
  let v := (c * R) • u
  have hv : ‖v‖ = c * R := by
    change ‖(c * R) • u‖ = c * R
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hc hR), hu, mul_one]
  have hl := norm_le_norm_sub_add v y
  rw [hv, norm_sub_rev v y] at hl
  have hh := norm_le_norm_sub_add y v
  rw [hv] at hh
  have hm := mul_le_mul_of_nonneg_right hδ hR
  constructor
  · linarith only [hl, hy, hm]
  · linarith only [hh, hy, hm]

private theorem separated_centers_not_both_near {c μ δ R : ℝ} (hc : 0 ≤ c) (hR : 0 < R)
    (hδ : 2 * δ < c * μ) {u v y : Signal d} (huv : μ ≤ dist u v)
    (hu : ‖y - (c * R) • u‖ ≤ δ * R) (hv : ‖y - (c * R) • v‖ ≤ δ * R) : False := by
  have hsep : c * R * μ ≤ dist ((c * R) • u) ((c * R) • v) := by
    rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hc hR.le)]
    exact mul_le_mul_of_nonneg_left (by simpa only [dist_eq_norm] using huv) (mul_nonneg hc hR.le)
  have htri := dist_triangle ((c * R) • u) y ((c * R) • v)
  rw [dist_comm ((c * R) • u) y] at htri
  have hu' : dist y ((c * R) • u) ≤ δ * R := by rw [dist_eq_norm]; exact hu
  have hv' : dist y ((c * R) • v) ≤ δ * R := by rw [dist_eq_norm]; exact hv
  have hlt := mul_lt_mul_of_pos_right hδ hR
  linarith only [hsep, htri, hu', hv', hlt]

/-- A single positive width works for both the annular inclusion and pairwise
separation in every direction with the given separation threshold. -/
theorem scaledWindow_eventually_annulus_disjoint (d : ℕ) {σ μ ρ : ℝ}
    (hc : 0 < crossoverSlope σ) (hμ : 0 < μ) (hρ : 0 < ρ) :
    ∃ ε > (0 : ℝ), ∀ᶠ R in atTop,
      (∀ u : Signal d, ‖u‖ = 1 → scaledWindow σ ε R u ⊆ annulus d (crossoverSlope σ) ρ R) ∧
      (∀ u v : Signal d, ‖u‖ = 1 → ‖v‖ = 1 → μ ≤ dist u v →
        Disjoint (scaledWindow σ ε R u) (scaledWindow σ ε R v)) := by
  let δ := min ρ (crossoverSlope σ * μ / 3)
  have hcμ := mul_pos hc hμ
  have hδ : 0 < δ := lt_min hρ (by positivity)
  have hδρ : δ ≤ ρ := min_le_left _ _
  have hδμ : 2 * δ < crossoverSlope σ * μ :=
    calc
      _ ≤ 2 * (crossoverSlope σ * μ / 3) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)
      _ < _ := by linarith only [hcμ]
  obtain ⟨ε, hε, h⟩ := scaledWindow_eventually_near d σ hδ
  refine ⟨ε, hε, ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ), h] with R hR hnear
  constructor
  · intro u hu y hy
    exact near_mem_annulus hc.le hR.le hδρ hu (hnear u hu y hy)
  · intro u v hu hv huv
    exact Set.disjoint_left.mpr fun y hyu hyv =>
      separated_centers_not_both_near hc.le hR hδμ huv (hnear u hu y hyu) (hnear v hv y hyv)

/-- The window geometry in the manuscript's actual tariff limit, with
R = observationScale t and Y₀ = observationLevel σ R. -/
theorem crossoverWindow_eventually_annulus_disjoint (d : ℕ) {σ μ ρ : ℝ}
    (hσ : 1 / 2 < σ) (hμ : 0 < μ) (hρ : 0 < ρ) :
    ∃ ε > (0 : ℝ), ∀ᶠ t in cheapLimit,
      let R := observationScale t
      (∀ u : Signal d, ‖u‖ = 1 → scaledWindow σ ε R u ⊆ annulus d (crossoverSlope σ) ρ R) ∧
      (∀ u v : Signal d, ‖u‖ = 1 → ‖v‖ = 1 → μ ≤ dist u v →
        Disjoint (scaledWindow σ ε R u) (scaledWindow σ ε R v)) := by
  have hc : 0 < crossoverSlope σ := by unfold crossoverSlope; linarith [signalRadius_gt_two hσ]
  obtain ⟨ε, hε, h⟩ := scaledWindow_eventually_annulus_disjoint d hc hμ hρ
  exact ⟨ε, hε, observationScale_tendsto.eventually h⟩

#print axioms crossoverWindow_eventually_annulus_disjoint

end Journal.WindowSeparation
