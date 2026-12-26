import Profitable.Events
import Mathlib.Analysis.Normed.Affine.AddTorsor

namespace Journal.QuantumGeometry

open Journal.Gaussian Journal.Profitable Metric Set

noncomputable section

variable {d : ℕ}

/-- A uniform budget for the sector diameter, the radial tolerance, the
bin error divided by R, and the observation ball radius divided by R. -/
def observationMargin (σ D : ℝ) : ℝ :=
  (1 - signalRadius σ * D / 2) / 8

/-- A uniform bound, strictly below one, on the observation error divided by R. -/
def noiseRadius (σ D : ℝ) : ℝ :=
  1 - 2 * observationMargin σ D

theorem observation_constants {σ D : ℝ} (hσ : 1 / 2 < σ) (hD : 0 < D)
    (hgap : signalRadius σ * D < 2) :
    0 < observationMargin σ D ∧ observationMargin σ D < 1 / 8 ∧
      0 < noiseRadius σ D ∧ noiseRadius σ D < 1 ∧
      3 * observationMargin σ D ≤ noiseRadius σ D ∧
      signalRadius σ * D / 2 + 5 * observationMargin σ D ≤ noiseRadius σ D := by
  have ha : 0 < signalRadius σ := lt_trans (by norm_num) (signalRadius_gt_two hσ)
  have hpos := mul_pos ha hD
  have hm : 0 < observationMargin σ D := by unfold observationMargin; linarith
  have hm' : observationMargin σ D < 1 / 8 := by unfold observationMargin; linarith
  refine ⟨hm, hm', ?_, ?_, ?_, ?_⟩
  · unfold noiseRadius; linarith
  · unfold noiseRadius; linarith
  · unfold noiseRadius; linarith
  · unfold noiseRadius observationMargin; linarith

/-- Radial normalization of a nonzero representative in physical coordinates. -/
def unitDirection (x : Signal d) : Signal d :=
  ‖x‖⁻¹ • x

theorem norm_unitDirection {x : Signal d} (hx : 0 < ‖x‖) : ‖unitDirection x‖ = 1 := by
  rw [unitDirection, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hx),
    inv_mul_cancel₀ hx.ne']

theorem dist_radial_point {x : Signal d} (hx : 0 < ‖x‖) (h : ℝ) :
    dist x (h • unitDirection x) = |‖x‖ - h| := by
  have he : ‖x‖ • unitDirection x = x := by
    rw [unitDirection, smul_smul, mul_inv_cancel₀ hx.ne', one_smul]
  calc
    _ = dist (‖x‖ • unitDirection x) (h • unitDirection x) := by rw [he]
    _ = _ := by rw [dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs, norm_unitDirection hx, mul_one]

/-- Nominal leading point for a representative that comes from the actual
retained event. No directional approximation assumption is needed here. -/
theorem retained_direction_geometry {σ η ε t : ℝ} (hR : 0 < observationScale t)
    (hε : 0 ≤ ε) {q : Transcript d} (hq : q ∈ retainedEvent d σ η ε t) :
    ‖unitDirection q.2.1‖ = 1 ∧
      dist q.2.1 ((signalRadius σ * observationScale t) • unitDirection q.2.1) ≤
        3 * ε * observationScale t := by
  have hpos : 0 < ‖q.2.1‖ :=
    (positive_effort_norms ((mem_profitableEvent.mp (mem_retainedEvent.mp hq).1).2.2)).1
  have hgeom := retainedEvent_scaled_geometry hR hq
  have hlo := (le_div_iff₀ hR).1 hgeom.2.2.1
  have hhi := (div_lt_iff₀ hR).1 hgeom.2.2.2.1
  refine ⟨norm_unitDirection hpos, ?_⟩
  rw [dist_radial_point hpos, abs_le]
  exact ⟨by linarith only [hlo], by linarith only [hhi, mul_nonneg hε hR.le]⟩

/-- All observations in the midpoint test ball have a uniform subunit noise
radius for both entire physical bins. The hypotheses on the bins are their
bounds around the two physical representatives. -/
theorem conflict_midpoint_ball {σ D ε R : ℝ}
    (hσ : 1 / 2 < σ) (hD : 0 < D) (hgap : signalRadius σ * D < 2)
    (hR : 0 < R) (hε : ε ≤ observationMargin σ D)
    {c₁ c₂ e₁ e₂ : Signal d} (hchord : dist e₁ e₂ ≤ D)
    (hc₁ : dist c₁ ((signalRadius σ * R) • e₁) ≤ 3 * ε * R)
    (hc₂ : dist c₂ ((signalRadius σ * R) • e₂) ≤ 3 * ε * R)
    {S₁ S₂ : Set (Signal d)}
    (hS₁ : ∀ u ∈ S₁, dist u c₁ ≤ observationMargin σ D * R)
    (hS₂ : ∀ u ∈ S₂, dist u c₂ ≤ observationMargin σ D * R) :
    ∀ u ∈ S₁ ∪ S₂, ∀ y ∈ ball (midpoint ℝ c₁ c₂) (observationMargin σ D * R),
      ‖y - u‖ ≤ noiseRadius σ D * R := by
  let a := signalRadius σ
  let m := midpoint ℝ c₁ c₂
  have ha : 0 < a := lt_trans (by norm_num) (signalRadius_gt_two hσ)
  let v₁ : Signal d := (a * R) • e₁
  let v₂ : Signal d := (a * R) • e₂
  have hlead : dist v₁ v₂ ≤ (a * D) * R := by
    dsimp only [v₁, v₂]
    rw [dist_smul₀, Real.norm_eq_abs, abs_of_pos (mul_pos ha hR)]
    exact (mul_le_mul_of_nonneg_left hchord (mul_pos ha hR).le).trans_eq (by ring)
  have hcentres : dist c₁ c₂ ≤ (a * D + 6 * ε) * R := by
    have h₁ := dist_triangle c₁ v₁ c₂
    have h₂ := dist_triangle v₁ v₂ c₂
    rw [dist_comm v₂ c₂] at h₂
    change dist c₁ v₁ ≤ 3 * ε * R at hc₁
    change dist c₂ v₂ ≤ 3 * ε * R at hc₂
    linarith only [h₁, h₂, hlead, hc₁, hc₂]
  have hm₁ : dist m c₁ ≤ (a * D / 2 + 3 * ε) * R := by
    rw [show dist m c₁ = dist c₁ c₂ / 2 by
      norm_num [m, dist_midpoint_left, div_eq_mul_inv, mul_comm]]
    linarith only [hcentres]
  have hm₂ : dist m c₂ ≤ (a * D / 2 + 3 * ε) * R := by
    rw [show dist m c₂ = dist c₁ c₂ / 2 by
      norm_num [m, dist_midpoint_right, div_eq_mul_inv, mul_comm]]
    linarith only [hcentres]
  have hreserve : a * D / 2 + 3 * ε + 2 * observationMargin σ D ≤ noiseRadius σ D := by
    have h := (observation_constants hσ hD hgap).2.2.2.2.2
    dsimp only [a]
    linarith only [h, hε]
  intro u hu y hy
  have hobs : dist y m ≤ observationMargin σ D * R := (mem_ball.1 hy).le
  have hlocal (c : Signal d) (hc : dist m c ≤ (a * D / 2 + 3 * ε) * R)
      (hu : dist u c ≤ observationMargin σ D * R) : ‖y - u‖ ≤ noiseRadius σ D * R := by
    rw [← dist_eq_norm]
    have h₁ := dist_triangle y m u
    have h₂ := dist_triangle m c u
    rw [dist_comm c u] at h₂
    linarith only [h₁, h₂, hobs, hc, hu, mul_le_mul_of_nonneg_right hreserve hR.le]
  rcases hu with hu | hu
  · exact hlocal c₁ hm₁ (hS₁ u hu)
  · exact hlocal c₂ hm₂ (hS₂ u hu)

/-- The physical midpoint ball specialized to representatives from the two
actual retained bins. -/
theorem retained_midpoint_ball {σ D η ε t : ℝ}
    (hσ : 1 / 2 < σ) (hD : 0 < D) (hgap : signalRadius σ * D < 2)
    (hR : 0 < observationScale t) (hε₀ : 0 ≤ ε) (hε : ε ≤ observationMargin σ D)
    {q₁ q₂ : Transcript d} (hq₁ : q₁ ∈ retainedEvent d σ η ε t)
    (hq₂ : q₂ ∈ retainedEvent d σ η ε t)
    (hchord : dist (unitDirection q₁.2.1) (unitDirection q₂.2.1) ≤ D)
    {S₁ S₂ : Set (Signal d)}
    (hS₁ : ∀ u ∈ S₁, dist u q₁.2.1 ≤ observationMargin σ D * observationScale t)
    (hS₂ : ∀ u ∈ S₂, dist u q₂.2.1 ≤ observationMargin σ D * observationScale t) :
    ∀ u ∈ S₁ ∪ S₂,
      ∀ y ∈ ball (midpoint ℝ q₁.2.1 q₂.2.1) (observationMargin σ D * observationScale t),
        ‖y - u‖ ≤ noiseRadius σ D * observationScale t :=
  conflict_midpoint_ball hσ hD hgap hR hε hchord
    (retained_direction_geometry hR hε₀ hq₁).2 (retained_direction_geometry hR hε₀ hq₂).2 hS₁ hS₂

#print axioms observation_constants
#print axioms retained_direction_geometry
#print axioms conflict_midpoint_ball
#print axioms retained_midpoint_ball

end
end Journal.QuantumGeometry
