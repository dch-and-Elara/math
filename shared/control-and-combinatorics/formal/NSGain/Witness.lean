import ClassicalAchieve.Penalty
import Fractional.Admissibility

namespace Journal.NSGain

set_option maxRecDepth 4096
set_option maxHeartbeats 900000

open Gaussian Gaussian.Threshold Fractional MeasureTheory Set
open scoped ENNReal

noncomputable section

variable {d n : ℕ}

def source (e : Fin n → Signal d) (σ m t : ℝ) : SourceRule d n :=
  SourceRule.ofRegions (ClassicalAchieve.plateaux e σ m t)
    (fun i => assigned_measurable e (fun _ => m) σ (observationScale t) i)
    (assigned_disjoint e (fun _ => m) σ (observationScale t))

theorem source_some (e : Fin n → Signal d) (σ m t : ℝ) (x : Signal d) (i : Fin n) :
    (source e σ m t).mode x = some i ↔ x ∈ ClassicalAchieve.plateaux e σ m t i :=
  SourceRule.ofRegions_mode _ _ _ x i

theorem source_none (e : Fin n → Signal d) (σ m t : ℝ) (x : Signal d) :
    (source e σ m t).mode x = none ↔ ∀ i, x ∉ ClassicalAchieve.plateaux e σ m t i := by
  constructor
  · intro h i hi
    have := (source_some e σ m t x i).mpr hi
    rw [h] at this
    cases this
  · intro h
    cases hs : (source e σ m t).mode x with
    | none => rfl
    | some i => exact (h i ((source_some e σ m t x i).mp hs)).elim

def schedule (w : Weights n) (e : Fin n → Signal d) (σ z r t : ℝ) : Schedule d n w :=
  nearestSchedule w (ClassicalAchieve.centres e σ z (observationScale t)) (r * observationScale t)

def sender (e : Fin n → Signal d) (σ z t : ℝ) : Actions d n :=
  plateauActions (affineSlope σ t) (ClassicalAchieve.centres e σ z (observationScale t))

def receiver (w : Weights n) (e : Fin n → Signal d) (σ m z t : ℝ) : Actions d n :=
  mixtureReadout w (Journal.Receiver.betaSlope σ t) (ClassicalAchieve.centres e σ z (observationScale t))
    (ClassicalAchieve.mass e σ m t) (ClassicalAchieve.backing σ t)
    (ClassicalAchieve.backing_measurable σ t)

/-- The actual fractional plateau strategy under the paper's Gaussian channel. -/
def witness (w : Weights n) (e : Fin n → Signal d) (σ m z r t : ℝ) : NonSignalingPolicy d :=
  plateauMixturePolicy w (source e σ m t) (affineSlope σ t) (Journal.Receiver.betaSlope σ t)
    (ClassicalAchieve.centres e σ z (observationScale t)) (r * observationScale t)
    (ClassicalAchieve.mass e σ m t) (ClassicalAchieve.backing σ t)
    (ClassicalAchieve.backing_measurable σ t)

theorem witness_eq_policy (w : Weights n) (e : Fin n → Signal d) (σ m z r t : ℝ) :
    witness w e σ m z r t =
      policy (source e σ m t) (schedule w e σ z r t) (sender e σ z t) (receiver w e σ m z t) := rfl

theorem witness_finiteMoments (w : Weights n) (e : Fin n → Signal d) (σ m z r t : ℝ) :
    FiniteActionMoments σ (witness w e σ m z r t) :=
  plateauMixturePolicy_finiteMoments σ w _ _ _ _ _ _ _
    (ClassicalAchieve.backing_measurable σ t)
    (fun y => (ClassicalAchieve.backing_pos σ t y).le) (fun _ => measureReal_nonneg)

theorem value_le_witness_cost (w : Weights n) (e : Fin n → Signal d) (σ m z r t : ℝ) :
    nonsignalingValue d σ t ≤ policyCost σ t (witness w e σ m z r t) :=
  nonsignalingValue_le_plateauMixturePolicy σ t w _ _ _ _ _ _ _
    (ClassicalAchieve.backing_measurable σ t)
    (fun y => (ClassicalAchieve.backing_pos σ t y).le) (fun _ => measureReal_nonneg)

def offerSet (w : Weights n) (e : Fin n → Signal d) (σ z r t : ℝ) (i : Fin n) :
    Set (Signal d) :=
  {y | i ∈ (schedule w e σ z r t).offers y}

theorem offerSet_measurable (w : Weights n) (e : Fin n → Signal d) (σ z r t : ℝ) (i : Fin n) :
    MeasurableSet (offerSet w e σ z r t i) :=
  (schedule w e σ z r t).measurable_offers
    (Set.to_countable {s : Finset (Fin n) | i ∈ s}).measurableSet

theorem offerSet_dist_lt {w : Weights n} {e : Fin n → Signal d} {σ z r t : ℝ} {i : Fin n}
    {y : Signal d} (hy : y ∈ offerSet w e σ z r t i) :
    dist y (ClassicalAchieve.centres e σ z (observationScale t) i) < r * observationScale t :=
  nearestOffers_inside w _ _ hy

/-- Noise events are parameterized by the observation scale R. -/
def missEvent (w : Weights n) (e : Fin n → Signal d) (σ z r R : ℝ) (i : Fin n) : Set (Signal d) :=
  {q | i ∉ nearestOffers w (ClassicalAchieve.centres e σ z R) (r * R)
    (ClassicalAchieve.centres e σ z R i + q)}

theorem missEvent_measurable (w : Weights n) (e : Fin n → Signal d) (σ z r R : ℝ) (i : Fin n) :
    MeasurableSet (missEvent w e σ z r R i) :=
  ((nearestOffers_measurable w (ClassicalAchieve.centres e σ z R) (r * R)).comp
    (show Measurable (fun q => ClassicalAchieve.centres e σ z R i + q) by fun_prop))
    (Set.to_countable {s : Finset (Fin n) | i ∉ s}).measurableSet

theorem mem_missEvent_iff (w : Weights n) (e : Fin n → Signal d) (σ z r t : ℝ)
    (i : Fin n) (q : Signal d) :
    q ∈ missEvent w e σ z r (observationScale t) i ↔
      ClassicalAchieve.centres e σ z (observationScale t) i + q ∉ offerSet w e σ z r t i := Iff.rfl

def tracking (σ : ℝ) (p : NonSignalingPolicy d) : ℝ≥0∞ :=
  ∫⁻ q, ENNReal.ofReal (‖q.2.1 - q.2.2‖ ^ 2) ∂actualLaw σ p

def centralDensity (w : Weights n) (σ t : ℝ) (i : Fin n) (y : Signal d) :=
  w.mass i * ClassicalAchieve.backing σ t y

def activeDensity (w : Weights n) (e : Fin n → Signal d) (σ m z t : ℝ) (i : Fin n) (y : Signal d) :=
  w.mass i * ClassicalAchieve.active e σ m z t i y

def overlapLoss (w : Weights n) (e : Fin n → Signal d) (σ m z r t : ℝ) (i : Fin n) : ℝ≥0∞ :=
  ∫⁻ y in offerSet w e σ z r t i, ENNReal.ofReal
    (overlapFactor (centralDensity w σ t i y) (activeDensity w e σ m z t i y) *
      ‖ClassicalAchieve.centres e σ z (observationScale t) i - ClassicalAchieve.baseAction σ t y‖ ^ 2)

def missPenalty (w : Weights n) (e : Fin n → Signal d) (σ m z r t : ℝ) (i : Fin n) : ℝ :=
  w.mass i * ClassicalAchieve.mass e σ m t i * ∫ q in missEvent w e σ z r (observationScale t) i,
    ClassicalAchieve.missBound (height σ (observationScale t) z) q ∂sourceLaw d 1

theorem missPenalty_nonneg (w : Weights n) (e : Fin n → Signal d) (σ m z r t : ℝ)
    (i : Fin n) : 0 ≤ missPenalty w e σ m z r t i :=
  mul_nonneg (mul_nonneg (w.nonneg i) measureReal_nonneg)
    (integral_nonneg fun _ => by unfold ClassicalAchieve.missBound; positivity)

theorem receiver_none (w : Weights n) (e : Fin n → Signal d) (σ m z t : ℝ) (y : Signal d) :
    (receiver w e σ m z t).action none y = ClassicalAchieve.baseAction σ t y := rfl

theorem receiver_some (w : Weights n) (e : Fin n → Signal d) (σ m z t : ℝ)
    (i : Fin n) (y : Signal d) :
    let A := centralDensity w σ t i y
    let B := activeDensity w e σ m z t i y
    (receiver w e σ m z t).action (some i) y =
      (A / (A + B)) • ClassicalAchieve.baseAction σ t y +
        (B / (A + B)) • ClassicalAchieve.centres e σ z (observationScale t) i := by
  simp only [receiver, mixtureReadout, centralDensity, activeDensity, ClassicalAchieve.active,
    ClassicalAchieve.baseAction, mul_assoc]

private theorem ratio_norm {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (x : Signal d) :
    ‖(a / (a + b)) • x‖ ≤ ‖x‖ := by
  have hd := add_nonneg ha hb
  have hle : a / (a + b) ≤ 1 := by
    rcases hd.eq_or_lt with h | h
    · rw [← h, div_zero]; norm_num
    · exact (div_le_iff₀ h).mpr (by linarith)
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg ha hd)]
  exact mul_le_of_le_one_left (norm_nonneg _) hle

theorem receiver_norm (w : Weights n) (e : Fin n → Signal d) (he : ∀ i, ‖e i‖ = 1)
    (σ m z t : ℝ) (v : Outcome n) (y : Signal d) :
    ‖(receiver w e σ m z t).action v y‖ ≤ ‖y‖ + |height σ (observationScale t) z| := by
  cases v with
  | none =>
    rw [receiver_none]
    exact (ClassicalAchieve.baseAction_norm σ t y).trans (le_add_of_nonneg_right (abs_nonneg _))
  | some i =>
    let A := centralDensity w σ t i y
    let B := activeDensity w e σ m z t i y
    have ha : 0 ≤ A := mul_nonneg (w.nonneg i) (ClassicalAchieve.backing_pos σ t y).le
    have hb : 0 ≤ B := mul_nonneg (w.nonneg i) (ClassicalAchieve.active_nonneg e σ m z t i y)
    rw [receiver_some]
    change ‖(A / (A + B)) • _ + (B / (A + B)) • _‖ ≤ _
    refine (norm_add_le _ _).trans (add_le_add
      ((ratio_norm ha hb _).trans (ClassicalAchieve.baseAction_norm σ t y)) ?_)
    rw [add_comm A B]
    exact (ratio_norm hb ha _).trans_eq (ClassicalAchieve.centre_norm e he σ z _ i)

theorem miss_square_bound (w : Weights n) (e : Fin n → Signal d) (he : ∀ i, ‖e i‖ = 1)
    (σ m z t : ℝ) (i : Fin n) (v : Outcome n) (q : Signal d) :
    let c := ClassicalAchieve.centres e σ z (observationScale t) i
    ‖c - (receiver w e σ m z t).action v (c + q)‖^2 ≤
      ClassicalAchieve.missBound (height σ (observationScale t) z) q := by
  intro c
  let H := height σ (observationScale t) z
  have hc : ‖c‖ = |H| := ClassicalAchieve.centre_norm e he _ _ _ _
  have hr : ‖(receiver w e σ m z t).action v (c + q)‖ ≤ ‖c + q‖ + |H| :=
    receiver_norm w e he σ m z t v (c + q)
  have hh : ‖c - (receiver w e σ m z t).action v (c + q)‖ ≤ 3 * |H| + ‖q‖ :=
    (norm_sub_le _ _).trans (by linarith [norm_add_le c q])
  apply (pow_le_pow_left₀ (norm_nonneg _) hh 2).trans
  change _ ≤ 18 * H^2 + 2 * ‖q‖^2
  nlinarith only [sq_nonneg (3 * |H| - ‖q‖), sq_abs H]

end

end Journal.NSGain
