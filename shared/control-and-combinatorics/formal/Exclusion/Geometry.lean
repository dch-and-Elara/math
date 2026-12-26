import Gaussian.GaussianModel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

namespace Journal.Exclusion

open Journal.Gaussian Metric Set

variable {d : ℕ}

/-- Open source, action, and observation balls with the strict gaps needed by localization. -/
structure Box (σ : ℝ) (x u : Signal d) where
  sourceRadius : ℝ
  sourceRadius_pos : 0 < sourceRadius
  actionRadius : ℝ
  actionRadius_pos : 0 < actionRadius
  observationCenter : Signal d
  observationRadius : ℝ
  observationRadius_pos : 0 < observationRadius
  sourceLower : ℝ
  sourceLower_pos : 0 < sourceLower
  source_norm : ∀ x' ∈ ball x sourceRadius, sourceLower ≤ ‖x'‖
  widerSigma : ℝ
  sigma_le : σ ≤ widerSigma
  ξ : ℝ
  source_exponent : sourceLower ^ 2 * ((σ⁻¹) ^ 2 - (widerSigma⁻¹) ^ 2) = ξ
  r : ℝ
  r_pos : 0 < r
  observation_norm : ∀ y ∈ ball observationCenter observationRadius, ‖y‖ ≤ r
  z : ℝ
  z_pos : 0 < z
  g : ℝ
  g_pos : 0 < g
  tracking_gap : ∀ u' ∈ ball u actionRadius, 3 * z + g ≤ ‖u'‖
  τ : ℝ
  observation_dist : ∀ u' ∈ ball u actionRadius, ∀ y ∈ ball observationCenter observationRadius,
    ‖y - u'‖ ≤ τ
  v : ℝ
  v_pos : 0 < v
  source_gap : v < ξ
  likelihood_gap : v < ξ + (1 - (r + 2 * z) ^ 2)
  noise_gap : v < 1 - τ ^ 2

noncomputable def Box.source {σ : ℝ} {x u : Signal d} (box : Box σ x u) : Set (Signal d) :=
  ball x box.sourceRadius

noncomputable def Box.action {σ : ℝ} {x u : Signal d} (box : Box σ x u) : Set (Signal d) :=
  ball u box.actionRadius

noncomputable def Box.observations {σ : ℝ} {x u : Signal d} (box : Box σ x u) : Set (Signal d) :=
  ball box.observationCenter box.observationRadius

theorem Box.mem_source {σ : ℝ} {x u : Signal d} (box : Box σ x u) : x ∈ box.source :=
  mem_ball_self box.sourceRadius_pos

theorem Box.mem_action {σ : ℝ} {x u : Signal d} (box : Box σ x u) : u ∈ box.action :=
  mem_ball_self box.actionRadius_pos

theorem Box.observations_nonempty {σ : ℝ} {x u : Signal d} (box : Box σ x u) : box.observations.Nonempty :=
  ⟨box.observationCenter, mem_ball_self box.observationRadius_pos⟩

/-- Construct the box from the strict failure of the exclusion radius. The observation center
    lies on the segment from zero to the proposed sender action. -/
theorem exists_box (σ κ : ℝ) (x u : Signal d) (hσ : 0 < σ) (hκ : 0 < κ)
    (hx : 0 < ‖x‖) (hu : κ ≤ ‖u‖) (hbad : ‖u‖ < 1 + √(1 + ‖x‖ ^ 2 / σ ^ 2)) :
    Nonempty (Box σ x u) := by
  let s := ‖x‖
  let m := ‖u‖
  let L := √(1 + s ^ 2 / σ ^ 2)
  have hm : 0 < m := hκ.trans_le hu
  have hL : 0 < L := Real.sqrt_pos.mpr (by positivity)
  have hLsq : L ^ 2 = 1 + s ^ 2 / σ ^ 2 := Real.sq_sqrt (by positivity)
  have hb : m - 1 < L := by
    change m < 1 + L at hbad
    linarith only [hbad]
  obtain ⟨θ, hθlo, hθhi⟩ := exists_between (lt_min (max_lt hm (by linarith : m - 1 < m)) (max_lt hL hb))
  have hθ : 0 < θ := (le_max_left _ _).trans_lt hθlo
  have hθm : θ < m := hθhi.trans_le (min_le_left _ _)
  have hθL : θ < L := hθhi.trans_le (min_le_right _ _)
  have hd : m - θ < 1 := by linarith only [(le_max_right 0 (m - 1)).trans_lt hθlo]
  let y₀ : Signal d := (θ / m) • u
  have hy₀ : ‖y₀‖ = θ := by
    rw [show ‖y₀‖ = ‖(θ / m) • u‖ from rfl, norm_smul, Real.norm_eq_abs,
      abs_of_pos (div_pos hθ hm), show ‖u‖ = m from rfl, div_mul_cancel₀ _ hm.ne']
  have hyu : dist y₀ u = m - θ := by
    have he : y₀ - u = (θ / m - 1) • u := by simp [y₀, sub_smul]
    have hn : θ / m - 1 < 0 := sub_neg.mpr ((div_lt_one hm).mpr hθm)
    rw [dist_eq_norm, he, norm_smul, Real.norm_eq_abs, abs_of_neg hn, show ‖u‖ = m from rfl]
    field_simp [hm.ne']
    ring
  obtain ⟨r, hθr, hrL⟩ := exists_between hθL
  have hr : 0 < r := hθ.trans hθr
  have hrsq : r ^ 2 < L ^ 2 := pow_lt_pow_left₀ hrL hr.le (by decide)
  rw [hLsq] at hrsq
  have hsrc : 0 < s ^ 2 / σ ^ 2 := div_pos (sq_pos_of_pos hx) (sq_pos_of_pos hσ)
  obtain ⟨ξ, hξlo, hξhi⟩ := exists_between (max_lt hsrc (by linarith only [hrsq] : r ^ 2 - 1 < s ^ 2 / σ ^ 2))
  have hξ : 0 < ξ := (le_max_left _ _).trans_lt hξlo
  have hrξ : r ^ 2 < 1 + ξ := by linarith only [(le_max_right 0 (r ^ 2 - 1)).trans_lt hξlo]
  have hsξ : ξ * σ ^ 2 < s ^ 2 := (lt_div_iff₀ (sq_pos_of_pos hσ)).mp hξhi
  have hsrt : √(ξ * σ ^ 2) < s := by
    calc
      _ < √(s ^ 2) := Real.sqrt_lt_sqrt (by positivity) hsξ
      _ = s := Real.sqrt_sq hx.le
  obtain ⟨s₀, hs₀lo, hs₀hi⟩ := exists_between hsrt
  have hs₀ : 0 < s₀ := (Real.sqrt_nonneg _).trans_lt hs₀lo
  have hs₀sq := pow_lt_pow_left₀ hs₀lo (Real.sqrt_nonneg _) (by decide : (2 : ℕ) ≠ 0)
  rw [Real.sq_sqrt (mul_nonneg hξ.le (sq_nonneg σ))] at hs₀sq
  let c := (σ⁻¹) ^ 2 - ξ / s₀ ^ 2
  have hc : 0 < c := by
    apply sub_pos.mpr
    rw [inv_pow, ← one_div]
    exact (div_lt_div_iff₀ (sq_pos_of_pos hs₀) (sq_pos_of_pos hσ)).mpr (by simpa using hs₀sq)
  have hcsq : √c ^ 2 = c := Real.sq_sqrt hc.le
  have hcinv : √c ≤ σ⁻¹ := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (inv_nonneg.mpr hσ.le)).mp
    rw [hcsq]
    exact sub_le_self _ (div_nonneg hξ.le (sq_nonneg _))
  let S := (√c)⁻¹
  have hS : σ ≤ S := by simpa only [inv_inv] using inv_anti₀ (Real.sqrt_pos.mpr hc) hcinv
  have hsourcePower : s₀ ^ 2 * ((σ⁻¹) ^ 2 - (S⁻¹) ^ 2) = ξ := by
    rw [show S⁻¹ = √c from inv_inv _, hcsq]
    dsimp only [c]
    rw [sub_sub_cancel]
    field_simp [hs₀.ne']
  let L' := √(1 + ξ)
  have hrL' : r < L' := by
    calc
      _ = √(r ^ 2) := (Real.sqrt_sq hr.le).symm
      _ < L' := Real.sqrt_lt_sqrt (sq_nonneg _) hrξ
  let z := min (κ / 12) ((L' - r) / 4)
  have hz : 0 < z := lt_min (by linarith only [hκ]) (by linarith only [hrL'])
  have hzκ : z ≤ κ / 12 := min_le_left _ _
  have hzL : z ≤ (L' - r) / 4 := min_le_right _ _
  have hgap₁ : 0 < ξ + (1 - (r + 2 * z) ^ 2) := by
    have hrl : r + 2 * z < L' := by linarith only [hzL, hrL']
    have hsq := pow_lt_pow_left₀ hrl (by positivity) (by decide : (2 : ℕ) ≠ 0)
    change (r + 2 * z) ^ 2 < (√(1 + ξ)) ^ 2 at hsq
    rw [Real.sq_sqrt (by positivity)] at hsq
    linarith only [hsq]
  let τ := (1 + (m - θ)) / 2
  have hτ : 0 < τ := by dsimp [τ]; linarith only [hθm]
  have hτ1 : τ < 1 := by dsimp [τ]; linarith only [hd]
  have hgap₂ : 0 < 1 - τ ^ 2 := sub_pos.mpr (by simpa using pow_lt_pow_left₀ hτ1 hτ.le (by decide : (2 : ℕ) ≠ 0))
  let ε := min (r - θ) (min (κ / 4) ((τ - (m - θ)) / 2))
  have hε : 0 < ε := lt_min (sub_pos.mpr hθr) (lt_min (by linarith only [hκ])
    (by dsimp [τ]; linarith only [hd]))
  have hεr : ε ≤ r - θ := min_le_left _ _
  have hεκ : ε ≤ κ / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hετ : ε ≤ (τ - (m - θ)) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  let v := min ξ (min (ξ + (1 - (r + 2 * z) ^ 2)) (1 - τ ^ 2)) / 2
  have hv₂ : 0 < min ξ (min (ξ + (1 - (r + 2 * z) ^ 2)) (1 - τ ^ 2)) := lt_min hξ (lt_min hgap₁ hgap₂)
  have hv : 0 < v := div_pos hv₂ (by norm_num)
  have hvlt : v < min ξ (min (ξ + (1 - (r + 2 * z) ^ 2)) (1 - τ ^ 2)) := by dsimp [v]; linarith only [hv₂]
  refine ⟨⟨s - s₀, sub_pos.mpr hs₀hi, ε, hε, y₀, ε, hε, s₀, hs₀, ?_, S, hS, ξ, hsourcePower,
    r, hr, ?_, z, hz, κ / 4, by linarith only [hκ], ?_, τ, ?_, v, hv,
    hvlt.trans_le (min_le_left _ _), hvlt.trans_le ((min_le_right _ _).trans (min_le_left _ _)),
    hvlt.trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩⟩
  · intro x' hx'
    have hdist : ‖x - x'‖ < s - s₀ := by simpa only [← dist_eq_norm, dist_comm x x'] using mem_ball.mp hx'
    have hnorm : s - ‖x'‖ ≤ ‖x - x'‖ := norm_sub_norm_le _ _
    linarith only [hdist, hnorm]
  · intro y hy
    have hdist : ‖y - y₀‖ < ε := by simpa only [← dist_eq_norm] using mem_ball.mp hy
    linarith only [hdist, norm_sub_norm_le y y₀, hy₀, hεr]
  · intro u' hu'
    have hdist : ‖u - u'‖ < ε := by simpa only [← dist_eq_norm, dist_comm u u'] using mem_ball.mp hu'
    linarith only [hdist, norm_sub_norm_le u u', hu, hεκ, hzκ, hκ]
  · intro u' hu' y hy
    have hdist : dist y u' ≤ dist y y₀ + dist y₀ u + dist u u' := by
      exact (dist_triangle y y₀ u').trans (by linarith only [dist_triangle y₀ u u'])
    rw [← dist_eq_norm]
    have hy' := mem_ball.mp hy
    have hu'' : dist u u' < ε := by simpa only [dist_comm u u'] using mem_ball.mp hu'
    linarith only [hdist, hy', hu'', hyu, hετ]

end Journal.Exclusion

#print axioms Journal.Exclusion.exists_box
