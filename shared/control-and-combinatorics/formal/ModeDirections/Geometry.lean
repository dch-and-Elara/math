import ClassicalSets.Source

namespace Journal.ModeDirections

open Journal.Gaussian Journal.Gaussian.Threshold Journal.ClassicalSets Filter Set
open scoped Topology

universe u

variable {d : ℕ}

private theorem dist_le_three {X : Type*} [PseudoMetricSpace X] (x y z w : X) :
    dist x w ≤ dist x y + dist y z + dist z w :=
  (dist_triangle x z w).trans (add_le_add (dist_triangle x y z) le_rfl)

set_option maxHeartbeats 550000 in
/-- At a fixed scale, the errors in the retained radial band and the mode
centres can be spent on a uniform separation of their directions. -/
theorem mode_directions_at_scale {σ μ b θ ε τ t η : ℝ}
    (hσ : 1 / 2 < σ) (hμ : 0 < μ) (hθ : 0 < θ)
    (hθb : θ ≤ b) (hθa : θ ≤ signalRadius σ / 2) (hθμ : θ ≤ μ / 8)
    (hε : ε ≤ θ / 4) (hR : 0 < observationScale t) (hτ : τ ≤ θ * observationScale t / 4)
    (p : DeterministicPolicy d) (I : Type u) (S : I → Set (Signal d)) (z : I → Signal d)
    (hne : ∀ i, (S i).Nonempty) (hS : ∀ i, S i ⊆ retainedSource σ η ε t p)
    (hcentre : ∀ i, ∀ x ∈ S i, dist (p.sender x) (z i) ≤ τ)
    (hsep : ∀ i j, i ≠ j → ∀ x ∈ S i, ∀ y ∈ S j,
      μ * observationScale t ≤ dist (p.sender x) (p.sender y)) :
    ∃ (H : I → ℝ) (e : I → Signal d),
      (∀ i, ‖e i‖ = 1 ∧ z i = H i • e i ∧ 0 < H i ∧
        |H i / observationScale t - signalRadius σ| ≤ b) ∧
      (∀ i j, i ≠ j → μ / (2 * signalRadius σ) ≤ dist (e i) (e j)) := by
  let A := signalRadius σ
  let R := observationScale t
  let H : I → ℝ := fun i => ‖z i‖
  let e : I → Signal d := fun i => (H i)⁻¹ • z i
  have hA : 0 < A := (by norm_num : (0 : ℝ) < 2).trans (signalRadius_gt_two hσ)
  have hAR : 0 < A * R := mul_pos hA hR
  have hεR : ε * R ≤ (θ / 4) * R := mul_le_mul_of_nonneg_right hε hR.le
  have hθR : 0 ≤ θ * R := mul_nonneg hθ.le hR.le
  have hrad (i : I) : |H i - A * R| ≤ θ * R := by
    obtain ⟨x,hx⟩ := hne i
    obtain ⟨_,_,hlo,hhi,_,_⟩ := retained_source_scaled_geometry hR (hS i hx)
    have hp₀ := (le_div_iff₀ hR).mp hlo
    have hp₁ := (div_le_iff₀ hR).mp hhi.le
    have hd : |‖p.sender x‖ - H i| ≤ τ := by
      exact (abs_norm_sub_norm_le _ _).trans (by simpa only [dist_eq_norm] using hcentre i x hx)
    obtain ⟨hd₀,hd₁⟩ := abs_le.mp hd
    apply abs_le.mpr
    change (A - 3 * ε) * R ≤ ‖p.sender x‖ at hp₀
    change ‖p.sender x‖ ≤ (A + 2 * ε) * R at hp₁
    exact ⟨by linarith only [hp₀, hd₁, hτ, hεR], by linarith only [hp₁, hd₀, hτ, hεR, hθR]⟩
  have hH (i : I) : 0 < H i := by
    have h₁ := (abs_le.mp (hrad i)).1
    have h₂ := mul_le_mul_of_nonneg_right hθa hR.le
    linarith only [h₁,h₂,hAR]
  have he (i : I) : ‖e i‖ = 1 := by
    dsimp only [e]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hH i))]
    exact inv_mul_cancel₀ (hH i).ne'
  have hz (i : I) : z i = H i • e i := by
    dsimp only [e]
    rw [smul_smul, mul_inv_cancel₀ (hH i).ne', one_smul]
  have hrad' (i : I) : |H i / R - A| ≤ b := by
    have heq : H i / R - A = (H i - A * R) / R := by
      field_simp [show R ≠ 0 from hR.ne']
    rw [heq, abs_div, abs_of_pos hR, div_le_iff₀ hR]
    exact (hrad i).trans (mul_le_mul_of_nonneg_right hθb hR.le)
  have hdirection (i : I) : dist (z i) ((A * R) • e i) ≤ θ * R := by
    rw [dist_eq_norm, hz i, ← sub_smul, norm_smul, Real.norm_eq_abs, he i, mul_one]
    exact hrad i
  refine ⟨H, e, fun i => ⟨he i, hz i, hH i, hrad' i⟩, ?_⟩
  intro i j hij
  obtain ⟨x,hx⟩ := hne i
  obtain ⟨y,hy⟩ := hne j
  have hc : μ * R ≤ τ + dist (z i) (z j) + τ :=
    (hsep i j hij x hx y hy).trans ((dist_le_three _ _ _ _).trans
      (add_le_add (add_le_add (hcentre i x hx) le_rfl) (by simpa only [dist_comm] using hcentre j y hy)))
  have hd : dist (z i) (z j) ≤ θ * R + (A * R) * dist (e i) (e j) + θ * R := by
    refine (dist_le_three (z i) ((A * R) • e i) ((A * R) • e j) (z j)).trans ?_
    rw [dist_smul₀, Real.norm_eq_abs, abs_of_pos hAR, dist_comm ((A * R) • e j)]
    exact add_le_add (add_le_add (hdirection i) le_rfl) (hdirection j)
  have hsmall := mul_le_mul_of_nonneg_right hθμ hR.le
  apply (mul_le_mul_iff_right₀ hAR).mp
  change (A * R) * (μ / (2 * A)) ≤ (A * R) * dist (e i) (e j)
  have hconst : (A * R) * (μ / (2 * A)) = μ * R / 2 := by field_simp [hA.ne']
  rw [hconst]
  have hμR : 0 ≤ μ * R := mul_nonneg hμ.le hR.le
  change θ * R ≤ μ / 8 * R at hsmall
  have hτ' : τ ≤ θ * R / 4 := hτ
  linarith only [hc, hd, hsmall, hτ', hμR]

/-- Directions separated by a positive constant depending only on the
fixed source scale and the original inter-mode separation. -/
theorem mode_directions (d : ℕ) {σ μ : ℝ} (hσ : 1 / 2 < σ) (hμ : 0 < μ) :
    ∃ μ' > (0 : ℝ), ∀ b > (0 : ℝ), ∃ ε₀ > (0 : ℝ), ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      ∀ᶠ t in cheapLimit, ∀ (p : DeterministicPolicy d) (η : ℝ) (I : Type u)
        (S : I → Set (Signal d)) (z : I → Signal d),
        (∀ i, (S i).Nonempty) → (∀ i, S i ⊆ retainedSource σ η ε t p) →
        (∀ i, ∀ x ∈ S i, dist (p.sender x) (z i) ≤ t ^ (1/8 : ℝ)) →
        (∀ i j, i ≠ j → ∀ x ∈ S i, ∀ y ∈ S j,
          μ * observationScale t ≤ dist (p.sender x) (p.sender y)) →
        ∃ (H : I → ℝ) (e : I → Signal d),
          (∀ i, ‖e i‖ = 1 ∧ z i = H i • e i ∧ 0 < H i ∧
            |H i / observationScale t - signalRadius σ| ≤ b) ∧
          (∀ i j, i ≠ j → μ' ≤ dist (e i) (e j)) := by
  have hA : 0 < signalRadius σ := (by norm_num : (0 : ℝ) < 2).trans (signalRadius_gt_two hσ)
  refine ⟨μ / (2 * signalRadius σ), by positivity, fun b hb => ?_⟩
  let θ := min b (min (signalRadius σ / 2) (μ / 8))
  have hθ : 0 < θ := lt_min hb (lt_min (by positivity) (by positivity))
  have hθb : θ ≤ b := min_le_left _ _
  have hθa : θ ≤ signalRadius σ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hθμ : θ ≤ μ / 8 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨θ / 4, by positivity, fun ε _ hε => ?_⟩
  have ht' : ∀ᶠ t in cheapLimit, 0 < t ∧ t < 1 :=
    eventually_cheapLimit_iff.mpr ⟨1,zero_lt_one,fun _ ht₀ ht₁ => ⟨ht₀,ht₁⟩⟩
  filter_upwards [ht', observationScale_tendsto.eventually (eventually_ge_atTop (4 / θ : ℝ))]
    with t ht hR
  have hR₀ : 0 < observationScale t := (div_pos (by norm_num) hθ).trans_le hR
  have hτ : t ^ (1/8 : ℝ) ≤ θ * observationScale t / 4 := by
    refine (Real.rpow_le_one ht.1.le ht.2.le (by norm_num)).trans ?_
    have h := (div_le_iff₀ hθ).mp hR
    linarith only [h]
  intro p η I S z hne hS hcentre hsep
  exact mode_directions_at_scale hσ hμ hθ hθb hθa hθμ hε hR₀ hτ p I S z hne hS hcentre hsep

#print axioms mode_directions_at_scale
#print axioms mode_directions

end Journal.ModeDirections
