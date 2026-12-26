import Receiver.Admissibility

namespace Journal.Receiver

open Journal.Gaussian MeasureTheory Matrix
open scoped BigOperators ENNReal Matrix.Norms.Elementwise

set_option maxRecDepth 4096
set_option maxHeartbeats 600000

noncomputable def trackingTerm {d : ℕ} (y u v : Signal d) : ℝ≥0∞ :=
  noiseLikelihood (y - u) * ENNReal.ofReal (‖u - v‖ ^ 2)

noncomputable def inactiveTrackingAt {d : ℕ} (sender : Sender d) (offers : OfferSchedule (Signal d))
    (receiver : LocalActions d) (x y : Signal d) : ℝ≥0∞ :=
  ∑ v : Outcome, ENNReal.ofReal (bornWeight (sender.mode x) (offers.labels y) none v) *
    trackingTerm y (sender.action none x) (receiver.action v y)

noncomputable def activeTrackingAt {d : ℕ} (sender : Sender d) (offers : OfferSchedule (Signal d))
    (receiver : LocalActions d) (x y : Signal d) : ℝ≥0∞ :=
  ∑ i : Label, ∑ v : Outcome, ENNReal.ofReal (bornWeight (sender.mode x) (offers.labels y) (some i) v) *
    trackingTerm y (sender.action (some i) x) (receiver.action v y)

noncomputable def marginalTrackingAt {d : ℕ} (sender : Sender d) (offers : OfferSchedule (Signal d))
    (receiver : LocalActions d) (x y : Signal d) : ℝ≥0∞ :=
  ∑ v : Outcome, ENNReal.ofReal (rho * bobEffect (offers.labels y) v).trace.re *
    trackingTerm y (sender.action none x) (receiver.action v y)

theorem inactiveTracking_le_marginal {d : ℕ} (sender : Sender d) (offers : OfferSchedule (Signal d))
    (receiver : LocalActions d) (x y : Signal d) :
    inactiveTrackingAt sender offers receiver x y ≤ marginalTrackingAt sender offers receiver x y := by
  apply Finset.sum_le_sum
  intro v _
  apply mul_le_mul_of_nonneg_right _ zero_le
  apply ENNReal.ofReal_le_ofReal
  rw [← bornWeight_column (sender.mode x) (offers.labels y) v, Fintype.sum_option]
  have h : 0 ≤ ∑ i : Label, bornWeight (sender.mode x) (offers.labels y) (some i) v :=
    Finset.sum_nonneg (fun i _ => bornWeight_nonneg (offers.orthogonal y) _ _ _)
  linarith

theorem activeTracking_no_label {d : ℕ} (sender : Sender d) (offers : OfferSchedule (Signal d))
    (receiver : LocalActions d) {x y : Signal d} (hm : sender.mode x = none) :
    activeTrackingAt sender offers receiver x y = 0 := by
  simp [activeTrackingAt, bornWeight, hm, alice_active_if]

theorem activeTracking_offered {d : ℕ} (sender : Sender d) (offers : OfferSchedule (Signal d))
    (receiver : LocalActions d) {x y : Signal d} {i : Label}
    (hm : sender.mode x = some i) (hi : i ∈ offers.labels y) :
    activeTrackingAt sender offers receiver x y = ENNReal.ofReal Cell.activationWeight *
      trackingTerm y (sender.action (some i) x) (receiver.action (some i) y) := by
  rw [activeTrackingAt, Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single (some i)]
    · rw [hm, match_probability hi]
    · intro v _ hv
      rw [hm, active_other_probability (offers.orthogonal y) hi hv, ENNReal.ofReal_zero, zero_mul]
    · simp
  · intro j _ hj
    have he : (some i : Outcome) ≠ some j := fun h => hj (Option.some.inj h).symm
    simp [hm, bornWeight, alice_active_if, he]
  · simp

/-- The receiver loss in the original physical law, split at the latent
activation event. This equality also applies when physical actions coincide. -/
theorem actualTracking_eq {d : ℕ} (σ : ℝ) (sender : Sender d)
    (offers : OfferSchedule (Signal d)) (receiver : LocalActions d) :
    (∫⁻ z, ENNReal.ofReal (‖z.2.1 - z.2.2‖ ^ 2) ∂
      Journal.Gaussian.actualLaw σ (policy sender offers receiver).toNonSignaling) =
      ∫⁻ x, ∫⁻ y, (inactiveTrackingAt sender offers receiver x y +
        activeTrackingAt sender offers receiver x y) ∂volume ∂sourceLaw d σ := by
  have hf : Measurable (fun z : Transcript d => ENNReal.ofReal (‖z.2.1 - z.2.2‖ ^ 2)) := by fun_prop
  rw [Journal.Receiver.actualLaw_lintegral σ sender offers receiver hf]
  refine lintegral_congr (fun x => lintegral_congr (fun y => ?_))
  rw [Fintype.sum_option]
  rfl

theorem actualTracking_le_marginal_add_active {d : ℕ} (σ : ℝ) (sender : Sender d)
    (offers : OfferSchedule (Signal d)) (receiver : LocalActions d) :
    (∫⁻ z, ENNReal.ofReal (‖z.2.1 - z.2.2‖ ^ 2) ∂
      Journal.Gaussian.actualLaw σ (policy sender offers receiver).toNonSignaling) ≤
      ∫⁻ x, ∫⁻ y, (marginalTrackingAt sender offers receiver x y +
        activeTrackingAt sender offers receiver x y) ∂volume ∂sourceLaw d σ := by
  rw [actualTracking_eq]
  exact lintegral_mono (fun x => lintegral_mono (fun y =>
    add_le_add (inactiveTracking_le_marginal sender offers receiver x y) le_rfl))

/-- Exact two-point square completion for the decoder used by the plateau policy. -/
theorem twoPoint_tracking {d : ℕ} (u z : Signal d) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    let v := (A / (A + B)) • u + (B / (A + B)) • z
    A * ‖v - u‖ ^ 2 + B * ‖v - z‖ ^ 2 = overlapFactor A B * ‖z - u‖ ^ 2 := by
  dsimp only
  by_cases hD : A + B = 0
  · have ha : A = 0 := by linarith
    have hb : B = 0 := by linarith
    simp [ha, hb, overlapFactor]
  have hsum : A / (A + B) + B / (A + B) = 1 := by
    rw [← add_div, div_self hD]
  let v := (A / (A + B)) • u + (B / (A + B)) • z
  have hu : v - u = (B / (A + B)) • (z - u) := by
    have he : u = (A / (A + B)) • u + (B / (A + B)) • u := by rw [← add_smul, hsum, one_smul]
    calc
      _ = v - ((A / (A + B)) • u + (B / (A + B)) • u) := congrArg (v - ·) he
      _ = _ := by dsimp only [v]; rw [smul_sub]; abel
  have hz : v - z = (A / (A + B)) • (u - z) := by
    have he : z = (A / (A + B)) • z + (B / (A + B)) • z := by rw [← add_smul, hsum, one_smul]
    calc
      _ = v - ((A / (A + B)) • z + (B / (A + B)) • z) := congrArg (v - ·) he
      _ = _ := by dsimp only [v]; rw [smul_sub]; abel
  change A * ‖v - u‖ ^ 2 + B * ‖v - z‖ ^ 2 = _
  rw [hu, hz, norm_smul, norm_smul, norm_sub_rev u z]
  simp only [Real.norm_eq_abs, mul_pow, sq_abs, overlapFactor]
  field_simp [hD]
  ring

theorem plateauReceiver_tracking (slope : ℝ) (height mass : Label → ℝ)
    (p₀ : Signal 4 → ℝ) (hp₀ : Measurable p₀) (hp : ∀ y, 0 ≤ p₀ y) (hmass : ∀ i, 0 ≤ mass i)
    (i : Label) (y : Signal 4) :
    let u := slope • y
    let z := height i • signalDirection i
    let A := Cell.receiverWeight * p₀ y
    let B := Cell.activationWeight * mass i * (noiseLikelihood (y - z)).toReal
    let v := (plateauReceiver slope height mass p₀ hp₀).action (some i) y
    A * ‖v - u‖ ^ 2 + B * ‖v - z‖ ^ 2 = overlapFactor A B * ‖z - u‖ ^ 2 :=
  twoPoint_tracking (slope • y) (height i • signalDirection i)
    (mul_nonneg Cell.receiverWeight_pos.le (hp y))
    (mul_nonneg (mul_nonneg Cell.activationWeight_pos.le (hmass i)) ENNReal.toReal_nonneg)

#print axioms actualTracking_eq
#print axioms actualTracking_le_marginal_add_active
#print axioms inactiveTracking_le_marginal
#print axioms activeTracking_offered
#print axioms plateauReceiver_tracking

end Journal.Receiver
