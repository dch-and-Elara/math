import NSGain.Witness
import ClassicalAchieve.Tracking

namespace Journal.NSGain

open Gaussian Gaussian.Threshold Fractional
open ClassicalAchieve (active active_nonneg affineTrackAt backing backing_eq_dilated backing_pos
  baseAction centres centre_norm scalarOverlap scalarOverlap_integrable scalarOverlap_nonneg)
open Journal.Receiver (betaSlope betaSlope_nonneg offeredWidth outputScale outputScale_pos)
open Filter MeasureTheory Set
open scoped ENNReal Topology

set_option maxRecDepth 4096
set_option maxHeartbeats 900000

noncomputable section

variable {d n : ℕ}

/-- The affine reference term cancels the posterior cross term in the physical source integral. -/
theorem affine_posterior (σ t : ℝ) (y v : Signal d) :
    affineTrackAt σ t y v = affineTrackAt σ t y (baseAction σ t y) +
      ENNReal.ofReal (backing σ t y * ‖v - baseAction σ t y‖^2) := by
  unfold affineTrackAt ClassicalAchieve.atom baseAction
  rw [ClassicalAchieve.beta_eq_gain, Posterior.posterior_lintegral_square,
    ENNReal.ofReal_mul (backing_pos σ t y).le]
  rw [norm_sub_rev v]
  rfl

theorem receiver_square_completion (w : Weights n) (e : Fin n → Signal d) (σ m z t : ℝ)
    (i : Fin n) (y : Signal d) :
    let u := baseAction σ t y
    let c := centres e σ z (observationScale t) i
    let v := (receiver w e σ m z t).action (some i) y
    let A := centralDensity w σ t i y
    let B := activeDensity w e σ m z t i y
    A * ‖v-u‖^2 + B * ‖v-c‖^2 = overlapFactor A B * ‖c-u‖^2 := by
  dsimp only
  rw [receiver_some]
  apply Journal.Receiver.twoPoint_tracking
  · exact mul_nonneg (w.nonneg i) (backing_pos σ t y).le
  · exact mul_nonneg (w.nonneg i) (active_nonneg e σ m z t i y)

theorem overlapFactor_scale {q A B : ℝ} (hA : 0 < A) (hB : 0 ≤ B) :
    overlapFactor (q * A) (q * B) = q * overlapFactor A B := by
  by_cases hq : q = 0
  · simp [hq, overlapFactor]
  have hAB : A + B ≠ 0 := (add_pos_of_pos_of_nonneg hA hB).ne'
  unfold overlapFactor
  rw [← mul_add]
  field_simp [hq, hAB]

theorem offer_width_bound (w : Weights n) (e : Fin n → Signal d) (he : ∀ i, ‖e i‖ = 1)
    (σ z r t : ℝ) (i : Fin n) {y : Signal d} (hy : y ∈ offerSet w e σ z r t i) :
    ‖centres e σ z (observationScale t) i - baseAction σ t y‖^2 ≤ offeredWidth σ z r t ^ 2 := by
  let R := observationScale t
  let c := centres e σ z R i
  have hc : ‖c‖ = |height σ R z| := centre_norm e he _ _ _ _
  have hdist : dist y c < r * R := offerSet_dist_lt (w := w) (e := e) (i := i) hy
  have hn : ‖y‖ ≤ |height σ R z| + r * R := by
    rw [dist_eq_norm] at hdist
    linarith [norm_le_norm_sub_add y c]
  apply pow_le_pow_left₀ (norm_nonneg _)
  refine (norm_sub_le _ _).trans ?_
  change ‖c‖ + ‖betaSlope σ t • y‖ ≤ _
  rw [hc, norm_smul, Real.norm_eq_abs, abs_of_nonneg (betaSlope_nonneg _ _)]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hn (betaSlope_nonneg _ _))

def singlePenalty (w : Weights n) (e : Fin n → Signal d) (σ m z r t : ℝ) (i : Fin n) :
    ℝ := w.mass i * ClassicalAchieve.singlePenalty e σ m z r t i

theorem singlePenalty_nonneg (w : Weights n) (e : Fin n → Signal d) (σ m z r t : ℝ) (i : Fin n) :
    0 ≤ singlePenalty w e σ m z r t i :=
  mul_nonneg (w.nonneg i) (ClassicalAchieve.singlePenalty_nonneg e σ m z r t i)

theorem overlapLoss_le (w : Weights n) (e : Fin n → Signal d) (he : ∀ i, ‖e i‖ = 1)
    (σ m z r t : ℝ) (i : Fin n) :
    overlapLoss w e σ m z r t i ≤ ENNReal.ofReal (singlePenalty w e σ m z r t i) := by
  let K := fun y : Signal d => overlapFactor (backing σ t y) (active e σ m z t i y)
  let L := offeredWidth σ z r t ^ 2
  let M := ENNReal.ofReal (w.mass i * L)
  have hl : 0 ≤ L := sq_nonneg _
  have hm : 0 ≤ w.mass i * L := mul_nonneg (w.nonneg i) hl
  have hk (y : Signal d) : 0 ≤ K y :=
    div_nonneg (mul_nonneg (backing_pos _ _ _).le (active_nonneg e σ m z t i y))
      (add_nonneg (backing_pos _ _ _).le (active_nonneg e σ m z t i y))
  have hh : (∫⁻ y, ENNReal.ofReal (K y)) ≤ ∫⁻ v, ENNReal.ofReal (scalarOverlap e σ m z t i v) := by
    simp only [K, backing_eq_dilated]
    simpa only [one_mul, active, centres, scalarOverlap, phi] using overlap_projection_bound
      (outputScale_pos σ t) (β := 1) zero_lt_one
      (show 0 ≤ ClassicalAchieve.mass e σ m t i from measureReal_nonneg)
      (height σ (observationScale t) z) (he i)
  calc
    _ ≤ ∫⁻ y in offerSet w e σ z r t i, M * ENNReal.ofReal (K y) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (offerSet_measurable w e σ z r t i)] with y hy
      rw [centralDensity, activeDensity, overlapFactor_scale (backing_pos σ t y)
        (active_nonneg e σ m z t i y)]
      unfold M
      rw [← ENNReal.ofReal_mul hm]
      apply ENNReal.ofReal_le_ofReal
      have H := mul_le_mul_of_nonneg_left (offer_width_bound w e he σ z r t i hy)
        (mul_nonneg (w.nonneg i) (hk y))
      change (w.mass i * K y) * _ ≤ (w.mass i * L) * K y
      rw [show (w.mass i * L) * K y = (w.mass i * K y) * L by ring]
      exact H
    _ ≤ ∫⁻ y, M * ENNReal.ofReal (K y) := setLIntegral_le_lintegral _ _
    _ ≤ _ := by
      rw [lintegral_const_mul' _ _ (show M ≠ ⊤ from ENNReal.ofReal_ne_top), singlePenalty,
        ClassicalAchieve.singlePenalty, ← mul_assoc, ENNReal.ofReal_mul hm,
        ofReal_integral_eq_lintegral_ofReal (scalarOverlap_integrable e σ m z t i)
          (ae_of_all _ (scalarOverlap_nonneg e σ m z t i))]
      exact mul_le_mul_of_nonneg_left hh (by positivity)

theorem singlePenalty_limit (w : Weights n) (e : Fin n → Signal d) (he : ∀ i, ‖e i‖ = 1)
    (hi : Function.Injective e) {σ m : ℝ} (hs : 1/2 < σ) (hm : 0 < m) (z r : ℝ) (i : Fin n) :
    Tendsto (fun t => singlePenalty w e σ m z r t i / (t * rareMassScale σ t)) cheapLimit
      (𝓝 (w.mass i * ClassicalAchieve.penaltyLimit σ m z)) := by
  simpa only [singlePenalty, mul_div_assoc] using
    (ClassicalAchieve.singlePenalty_limit e he hi hs hm z r i).const_mul (w.mass i)

end

end Journal.NSGain
