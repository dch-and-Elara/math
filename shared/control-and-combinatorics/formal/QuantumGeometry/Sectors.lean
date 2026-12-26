import QuantumGeometry.Balls
import SectorGrid.Sectors

namespace Journal.QuantumGeometry

open Journal.Gaussian Journal.SectorGrid Metric Set

noncomputable section

variable {d : ℕ}

theorem dist_eq_scale_mul {R : ℝ} (hR : 0 < R) (x y : Signal d) :
    dist x y = R * dist (R⁻¹ • x) (R⁻¹ • y) := by
  rw [dist_smul₀, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR), ← mul_assoc,
    mul_inv_cancel₀ hR.ne', one_mul]

/-- One observation ball works for all physical bins with representatives in a
single sector. The representative can vary with the signal. -/
theorem sector_observation_ball {σ D R g ρ : ℝ}
    (hσ : 1 / 2 < σ) (hD : 0 < D) (hgap : signalRadius σ * D < 2) (hR : 0 < R)
    (C : Sectors d g ρ) (hρ : ρ ≤ observationMargin σ D) (i : Fin C.count) :
    ∃ c : Signal d, R⁻¹ • c ∈ C.cell i ∧
      ∀ S : Set (Signal d),
        (∀ u ∈ S, ∃ h : Signal d, R⁻¹ • h ∈ C.cell i ∧
          dist u h ≤ observationMargin σ D * R) →
        ∀ u ∈ S, ∀ y ∈ ball c (observationMargin σ D * R),
          ‖y - u‖ ≤ noiseRadius σ D * R := by
  obtain ⟨v, hv⟩ := C.nonempty i
  let c := R • v
  have hc : R⁻¹ • c ∈ C.cell i := by
    dsimp only [c]
    rwa [smul_smul, inv_mul_cancel₀ hR.ne', one_smul]
  refine ⟨c, hc, ?_⟩
  intro S hS u hu y hy
  obtain ⟨h, hsector, hbin⟩ := hS u hu
  have hdist : dist h c ≤ observationMargin σ D * R := by
    rw [dist_eq_scale_mul hR, mul_comm (observationMargin σ D)]
    exact mul_le_mul_of_nonneg_left ((C.diameter_le i _ hsector _ hc).trans hρ) hR.le
  have hobs : dist y c ≤ observationMargin σ D * R := (mem_ball.1 hy).le
  have h₁ := dist_triangle y c u
  have h₂ := dist_triangle u h c
  rw [dist_comm c u] at h₁
  have hreserve := (observation_constants hσ hD hgap).2.2.2.2.1
  rw [← dist_eq_norm]
  linarith only [h₁, h₂, hobs, hdist, hbin, mul_le_mul_of_nonneg_right hreserve hR.le]

/-- A readout ball about a physical representative. Its separation is supplied
by the gap of the scaled sectors. -/
def readoutBall (c : Signal d) (g R : ℝ) : Set (Signal d) :=
  ball c (g / 4 * R)

theorem readoutBall_measurable (c : Signal d) (g R : ℝ) :
    MeasurableSet (readoutBall c g R) := isOpen_ball.measurableSet

theorem sector_centres_dist_lower {R g ρ : ℝ} (hR : 0 < R) (C : Sectors d g ρ)
    {i j : Fin C.count} (hij : i ≠ j) {c₁ c₂ : Signal d}
    (hc₁ : R⁻¹ • c₁ ∈ C.cell i) (hc₂ : R⁻¹ • c₂ ∈ C.cell j) :
    g * R ≤ dist c₁ c₂ := by
  rw [dist_eq_scale_mul hR, mul_comm g]
  exact mul_le_mul_of_nonneg_left (C.separation_le i j hij _ hc₁ _ hc₂) hR.le

private theorem readout_contains {g R : ℝ} (hg : 0 < g) (hR : 0 < R)
    {c u : Signal d} (hu : dist u c ≤ g / 8 * R) :
    u ∈ readoutBall c g R := by
  apply mem_ball.2 (hu.trans_lt ?_)
  exact mul_lt_mul_of_pos_right (by linarith) hR

private theorem readout_miss_dist {c u v : Signal d} {g R : ℝ}
    (hu : dist u c ≤ g / 8 * R) (hv : v ∈ (readoutBall c g R)ᶜ) :
    g / 8 * R ≤ dist u v := by
  have hvc : g / 4 * R ≤ dist v c := le_of_not_gt hv
  have ht := dist_triangle v u c
  rw [dist_comm v u] at ht
  linarith only [ht, hvc, hu]

/-- Coarse cross-sector separation permits two disjoint balls of physical
outputs. Each contains its entire fine signal cell. Any output outside that
cell's readout ball has distance at least gR/8 from its true signal. -/
theorem readout_balls_of_center_gap {g R : ℝ} (hg : 0 < g) (hR : 0 < R)
    {c₁ c₂ : Signal d} (hcentres : g * R ≤ dist c₁ c₂) {S₁ S₂ : Set (Signal d)}
    (hS₁ : ∀ u ∈ S₁, dist u c₁ ≤ g / 8 * R)
    (hS₂ : ∀ u ∈ S₂, dist u c₂ ≤ g / 8 * R) :
    Disjoint (readoutBall c₁ g R) (readoutBall c₂ g R) ∧
      S₁ ⊆ readoutBall c₁ g R ∧ S₂ ⊆ readoutBall c₂ g R ∧
      (∀ u ∈ S₁, ∀ v ∈ (readoutBall c₁ g R)ᶜ, g / 8 * R ≤ dist u v) ∧
      (∀ u ∈ S₂, ∀ v ∈ (readoutBall c₂ g R)ᶜ, g / 8 * R ≤ dist u v) := by
  refine ⟨?_, fun _ hu => readout_contains hg hR (hS₁ _ hu),
    fun _ hu => readout_contains hg hR (hS₂ _ hu),
    fun u hu _ hv => readout_miss_dist (hS₁ u hu) hv,
    fun u hu _ hv => readout_miss_dist (hS₂ u hu) hv⟩
  refine Set.disjoint_left.2 fun v hv₁ hv₂ => ?_
  have ht := dist_triangle_left c₁ c₂ v
  have h₁ : dist v c₁ < g / 4 * R := mem_ball.1 hv₁
  have h₂ : dist v c₂ < g / 4 * R := mem_ball.1 hv₂
  linarith only [ht, h₁, h₂, hcentres, mul_pos hg hR]

theorem cross_sector_readout_balls {g R ρ : ℝ} (hg : 0 < g) (hR : 0 < R)
    (C : Sectors d g ρ) {i j : Fin C.count} (hij : i ≠ j)
    {c₁ c₂ : Signal d} (hc₁ : R⁻¹ • c₁ ∈ C.cell i) (hc₂ : R⁻¹ • c₂ ∈ C.cell j)
    {S₁ S₂ : Set (Signal d)}
    (hS₁ : ∀ u ∈ S₁, dist u c₁ ≤ g / 8 * R)
    (hS₂ : ∀ u ∈ S₂, dist u c₂ ≤ g / 8 * R) :
    Disjoint (readoutBall c₁ g R) (readoutBall c₂ g R) ∧
      S₁ ⊆ readoutBall c₁ g R ∧ S₂ ⊆ readoutBall c₂ g R ∧
      (∀ u ∈ S₁, ∀ v ∈ (readoutBall c₁ g R)ᶜ, g / 8 * R ≤ dist u v) ∧
      (∀ u ∈ S₂, ∀ v ∈ (readoutBall c₂ g R)ᶜ, g / 8 * R ≤ dist u v) :=
  readout_balls_of_center_gap hg hR (sector_centres_dist_lower hR C hij hc₁ hc₂) hS₁ hS₂

/-- Squared separation for the binary measurement whose first outcome is the
left readout ball. These are the two geometric premises of the midpoint test. -/
theorem binary_readout_sq_gaps {g R : ℝ} (hg : 0 < g) (hR : 0 < R)
    {c₁ c₂ : Signal d} (hcentres : g * R ≤ dist c₁ c₂) {S₁ S₂ : Set (Signal d)}
    (hS₁ : ∀ u ∈ S₁, dist u c₁ ≤ g / 8 * R)
    (hS₂ : ∀ u ∈ S₂, dist u c₂ ≤ g / 8 * R) :
    (∀ u ∈ S₁, ∀ v ∈ (readoutBall c₁ g R)ᶜ, (g / 8 * R) ^ 2 ≤ ‖u - v‖ ^ 2) ∧
      (∀ u ∈ S₂, ∀ v ∈ readoutBall c₁ g R, (g / 8 * R) ^ 2 ≤ ‖u - v‖ ^ 2) := by
  obtain ⟨hd, _, _, h₁, h₂⟩ := readout_balls_of_center_gap hg hR hcentres hS₁ hS₂
  have hnonneg : 0 ≤ g / 8 * R := mul_nonneg (div_nonneg hg.le (by norm_num)) hR.le
  constructor
  · intro u hu v hv
    rw [← dist_eq_norm]
    exact pow_le_pow_left₀ hnonneg (h₁ u hu v hv) 2
  · intro u hu v hv
    rw [← dist_eq_norm]
    exact pow_le_pow_left₀ hnonneg (h₂ u hu v (fun he => Set.disjoint_left.1 hd hv he)) 2

#print axioms sector_observation_ball
#print axioms cross_sector_readout_balls
#print axioms binary_readout_sq_gaps

end
end Journal.QuantumGeometry
