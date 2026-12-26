import BinTail.Halfspace
import QuantumBins.Actual
import SourceBins.Grid

namespace Journal.BinTail

open Journal.Gaussian Journal.Gaussian.Threshold Journal.Profitable
open Journal.SignalGrid Journal.SourceBins Filter MeasureTheory Set
open scoped RealInnerProductSpace

variable {d : ℕ}

set_option maxHeartbeats 500000 in
/-- Transfer the profitable mark's projection to a nearby projection in the
same source box, allowing a displacement of the transmitted signal from the center. -/
theorem retained_projection_lower {σ η ε t H Δ w : ℝ} {e x x' u : Signal d}
    (hσ : 1 / 2 < σ) (hε : ε < 1 / 8) (hR : 0 < observationScale t)
    (he : ‖e‖ = 1) (hH : (signalRadius σ - 3 * ε) * observationScale t ≤ H)
    (hret : (x', u) ∈ retainedMark d σ η ε t)
    (hclose : dist u (H • e) ≤ Δ) (hbox : |⟪e, x⟫ - ⟪e, x'⟫| ≤ w) :
    (signalRadius σ / 2 - 3 * ε / 2) * observationScale t - (2 * Δ + w) ≤ ⟪e, x⟫ := by
  have ha := signalRadius_gt_two hσ
  have hH₀ : 0 < H := (mul_pos (by linarith only [ha, hε]) hR).trans_le hH
  have hx' : ‖x'‖ ≤ H := calc
    _ ≤ (signalRadius σ / 2 + ε) * observationScale t := hret.2.2.1
    _ ≤ (signalRadius σ - 3 * ε) * observationScale t :=
      mul_le_mul_of_nonneg_right (by linarith only [ha, hε]) hR.le
    _ ≤ H := hH
  have hprofit : 0 < effortPotential (x', u) := hret.1.2.2
  change 0 < 2 * ⟪x', u⟫ - ‖u‖ ^ 2 at hprofit
  rw [real_inner_comm u x'] at hprofit
  rw [dist_eq_norm] at hclose
  have hnorm : ‖H • e‖ = H := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hH₀, he, mul_one]
  have hgap : H - ‖u‖ ≤ Δ := by
    have h := norm_sub_norm_le (H • e) u
    rw [hnorm, norm_sub_rev] at h
    exact h.trans hclose
  have hsq : H ^ 2 - 2 * H * Δ ≤ ‖u‖ ^ 2 := by
    have h := mul_le_mul_of_nonneg_left hgap (show 0 ≤ 2 * H by positivity)
    linarith only [h, sq_nonneg (‖u‖ - H)]
  have herr : ⟪u - H • e, x'⟫ ≤ Δ * H := calc
    _ ≤ ‖u - H • e‖ * ‖x'‖ :=
      (le_abs_self _).trans (abs_real_inner_le_norm _ _)
    _ ≤ Δ * ‖x'‖ := mul_le_mul_of_nonneg_right hclose (norm_nonneg _)
    _ ≤ Δ * H := mul_le_mul_of_nonneg_left hx' ((norm_nonneg _).trans hclose)
  rw [inner_sub_left, real_inner_smul_left] at herr
  have hp : H / 2 - 2 * Δ ≤ ⟪e, x'⟫ := by
    apply (mul_le_mul_iff_right₀ hH₀).mp
    linarith only [hsq, herr, hprofit]
  linarith only [hp, (abs_le.mp hbox).1, hH]

/-- For any family of active projection bins in one fine cell, bound the
full source mass of their union. Each index has a retained sender mark witnessing activity. -/
theorem eventually_log_sourceMass_active_bins (d : ℕ) {σ δ ζ : ℝ}
    (hσ : 1 / 2 < σ) (hδ : 0 < δ) (hζ : 0 < ζ) :
    ∃ ε₀ > (0 : ℝ), ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ᶠ t in cheapLimit,
      ∀ (η H L : ℝ) (e : Signal d) (C : Set (Signal d)) (J : Finset (BinIndex L (t ^ ζ))),
        ‖e‖ = 1 → (signalRadius σ - 3 * ε) * observationScale t ≤ H →
        (∀ u ∈ C, dist u (H • e) ≤ gridConstant d * t ^ ζ) →
        (∀ i ∈ J, ∃ x' u, x' ∈ sourceBin e L (t ^ ζ) i ∧ u ∈ C ∧
          (x', u) ∈ retainedMark d σ η ε t) →
        Real.log ((sourceLaw d σ).real (⋃ i : ↑J, sourceBin e L (t ^ ζ) i.val) /
          rareMassScale σ t) ≤ δ * observationScale t ^ 2 := by
  obtain ⟨ε₀, hε₀, hhalf⟩ := eventually_log_sourceMass_halfspace d hσ hδ
  refine ⟨min ε₀ (1 / 8), lt_min hε₀ (by norm_num), ?_⟩
  intro ε hε hεsmall
  have hε₁ : ε < 1 / 8 := hεsmall.trans_le (min_le_right _ _)
  have ht : ∀ᶠ t in cheapLimit, 0 < t ∧ t < 1 :=
    eventually_cheapLimit_iff.mpr ⟨1, zero_lt_one, fun _ ht ht₁ => ⟨ht, ht₁⟩⟩
  let K := 2 * gridConstant d + 1
  have hK : 0 ≤ K := by
    have hgrid : 0 ≤ gridConstant d := (Real.sqrt_nonneg _).trans (le_max_left _ _)
    dsimp only [K]
    positivity
  filter_upwards [hhalf ε hε (hεsmall.trans_le (min_le_left _ _)), ht,
    observationScale_tendsto.eventually (eventually_gt_atTop (0 : ℝ)),
    observationScale_tendsto.eventually (eventually_ge_atTop (K / ε))] with t hmass ht hR hscale
  intro η H L e C J he hH hclose hactive
  apply hmass _ _ he
  intro x hx
  obtain ⟨i, hi⟩ := mem_iUnion.mp hx
  obtain ⟨x', u, hx', hu, hret⟩ := hactive i.val i.property
  have hproj := retained_projection_lower hσ hε₁ hR he hH hret (hclose u hu)
    (sourceBin_projection_diff hi hx')
  have hsmall : K * t ^ ζ ≤ ε * observationScale t := calc
    _ ≤ K * 1 := mul_le_mul_of_nonneg_left (Real.rpow_le_one ht.1.le ht.2.le hζ.le) hK
    _ = K := mul_one _
    _ ≤ _ := by
      simpa only [mul_comm] using (div_le_iff₀ hε).mp hscale
  dsimp only [K] at hsmall
  linarith only [hproj, hsmall, mul_nonneg hε.le hR.le]

/-- The mass bound applied to the actual fine-grid cell and its active source bins.
The lower bound on its height follows from its retained representative. -/
theorem eventually_log_sourceMass_retained_cell (d : ℕ) {σ δ ζ : ℝ}
    (hσ : 1 / 2 < σ) (hδ : 0 < δ) (hζ : 0 < ζ) :
    ∃ ε₀ > (0 : ℝ), ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ᶠ t in cheapLimit,
      ∀ (η L gap : ℝ) (A : Set (Transcript d)) (B : Journal.QuantumBins.Bins A (t ^ ζ) gap)
        (i : Fin B.count) (e : Signal d) (J : Finset (BinIndex L (t ^ ζ))),
        A ⊆ retainedEvent d σ η ε t → ‖e‖ = 1 → B.center i = ‖B.center i‖ • e →
        (∀ j ∈ J, ∃ q ∈ A, q.1.1 ∈ sourceBin e L (t ^ ζ) j ∧
          Journal.QuantumBins.transmitted q ∈ B.cell i) →
        Real.log ((sourceLaw d σ).real (⋃ j : ↑J, sourceBin e L (t ^ ζ) j.val) /
          rareMassScale σ t) ≤ δ * observationScale t ^ 2 := by
  obtain ⟨ε₀, hε₀, hbins⟩ := eventually_log_sourceMass_active_bins d hσ hδ hζ
  refine ⟨ε₀, hε₀, fun ε hε hεsmall => ?_⟩
  filter_upwards [hbins ε hε hεsmall] with t hbins
  intro η L gap A B i e J hA he hcenter hactive
  have hH : (signalRadius σ - 3 * ε) * observationScale t ≤ ‖B.center i‖ :=
    (mem_retainedEvent.mp (hA (B.representative_mem i).1)).2.2.2
  apply hbins η ‖B.center i‖ L e (B.cell i) J he hH
  · intro u hu
    rw [← hcenter]
    exact B.diameter_le i u hu _ (B.representative_mem i).2
  · intro j hj
    obtain ⟨q, hq, hsrc, hsend⟩ := hactive j hj
    exact ⟨q.1.1, Journal.QuantumBins.transmitted q, hsrc, hsend, hA hq⟩

end Journal.BinTail