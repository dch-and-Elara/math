import ModeEffort.Physical
import WindowProjection.Normalized
import Threshold.ScalarComparison
import Mathlib.Data.EReal.Operations

namespace Journal.ModeUpper

open Journal.Gaussian Journal.Gaussian.Threshold Journal.Window Journal.WindowProjection
open MeasureTheory
open scoped ENNReal

noncomputable section

variable {d : ℕ}

def modeWindow (σ ε t : ℝ) (e : Signal d) : Set (Signal d) :=
  let R := observationScale t
  crossoverWindow e (observationLevel σ R) (ε * R) (Real.log R)

def windowReach (σ ε t H : ℝ) : ℝ :=
  let R := observationScale t
  |observationLevel σ R - H| + ε * R + Real.log R

/-- The source effort uses the replaced centre, while the tracking costs use
the original policy. Extended reals retain the cost of a window with infinite
tracking loss. -/
def modeGain (σ ε t H β : ℝ) (p : DeterministicPolicy d) (e : Signal d)
    (S : Set (Signal d)) : EReal :=
  let W := modeWindow σ ε t e
  ((t * ∫ x in S, zeroGain (H • e) x ∂sourceLaw d σ : ℝ) : EReal) -
    ((rareTrackingOn σ p S W + ENNReal.ofReal β * centralTrackingOn p W : ℝ≥0∞) : EReal)

/-- The effective penalty multiplier after the physical window reduction. -/
def modeWeight (σ ε t H τ β : ℝ) (e : Signal d) : ℝ :=
  let R := observationScale t
  effectivePenaltyWeight σ R
    (β * (perpendicularMass e (Real.log R)).toReal * likelihoodFactor (windowReach σ ε t H) τ)
    (H - τ)

/-- Reduce the physical one-mode objective to the manuscript's scalar
finite-gain bound at the same mass and height. -/
theorem modeGain_le_finiteGain {σ ε t m z τ β : ℝ} (hσ : 1 / 2 < σ)
    (hε : 0 ≤ ε) (ht : 0 < t) (ht1 : t < 1) (hm : 0 ≤ m) (hτ : 0 ≤ τ)
    (hβ : 0 ≤ β) (hβ1 : β ≤ 1)
    (hR1 : 1 ≤ observationScale t) (hb : 0 < sourceLevel σ (observationScale t) / observationScale t)
    (hH : τ ≤ height σ (observationScale t) z)
    (p : DeterministicPolicy d) {e : Signal d} (he : ‖e‖ = 1)
    {S : Set (Signal d)} (hS : MeasurableSet S)
    (hmass : (sourceLaw d σ).real S = m * rareMassScale σ t)
    (hmode : ∀ x ∈ S, ‖p.sender x - height σ (observationScale t) z • e‖ ≤ τ) :
    let R := observationScale t
    let H := height σ R z
    let w := modeWeight σ ε t H τ β e
    modeGain σ ε t H β p e S ≤
      ((t * rareMassScale σ t * finiteGain σ ε R m z w : ℝ) : EReal) := by
  let R := observationScale t
  let H := height σ R z
  let W := modeWindow σ ε t e
  let L := windowReach σ ε t H
  let π := perpendicularMass e (Real.log R)
  let k := likelihoodFactor L τ
  let O := windowOverlap σ ε R m z
  let Q := t * rareMassScale σ t
  let w := modeWeight σ ε t H τ β e
  let B := Q * (w * signalRadius σ ^ 2 * O)
  have hR : 0 < R := zero_lt_one.trans_le hR1
  have hP : 0 < rareMassScale σ t := div_pos (phi_pos _) hR
  have hQ : 0 ≤ Q := mul_nonneg ht.le hP.le
  have ha : signalRadius σ ≠ 0 := by linarith [signalRadius_gt_two hσ]
  have hπ : ENNReal.ofReal π.toReal = π :=
    ENNReal.ofReal_toReal ((perpendicularMass_le_one e (Real.log R)).trans_lt ENNReal.one_lt_top).ne
  have hB : B = β * π.toReal * (Q * (k * ((H - τ) / R) ^ 2 * O)) := by
    unfold B w modeWeight effectivePenaltyWeight
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 ha)]
    change Q * (β * π.toReal * k * ((H - τ) / R) ^ 2 * O) = _
    ring
  have hB₀ : 0 ≤ B := by
    rw [hB]
    exact mul_nonneg (mul_nonneg hβ ENNReal.toReal_nonneg) (mul_nonneg hQ
      (mul_nonneg (mul_nonneg (likelihoodFactor_pos L τ).le (sq_nonneg _))
        (windowOverlap_nonneg hσ hR hm)))
  have hraw := window_loss_ge_scalar_at_scale σ p he hS ht ht1 hε hm hτ
    (Real.log_nonneg hR1) hH hmass hmode
  change π * ENNReal.ofReal (Q * (k * ((H - τ) / R) ^ 2 * O)) ≤
    centralTrackingOn p W + rareTrackingOn σ p S W at hraw
  have hpen : ENNReal.ofReal B ≤
      rareTrackingOn σ p S W + ENNReal.ofReal β * centralTrackingOn p W := by
    rw [hB, ENNReal.ofReal_mul (mul_nonneg hβ ENNReal.toReal_nonneg), ENNReal.ofReal_mul hβ,
      hπ, mul_assoc]
    refine (mul_le_mul_of_nonneg_left hraw zero_le).trans ?_
    rw [mul_add, add_comm (ENNReal.ofReal β * centralTrackingOn p W)]
    exact add_le_add (mul_le_of_le_one_left' (by simpa using ENNReal.ofReal_le_ofReal hβ1)) le_rfl
  have heff :=
    Journal.ModeEffort.normalized_mode_effort_le (by linarith : 0 < σ) hR hb
      (hτ.trans hH) he hS hmass
  have heff' : t * (∫ x in S, zeroGain (H • e) x ∂sourceLaw d σ) ≤
      Q * finiteEffort σ R m z := by
    change (∫ x in S, zeroGain (H • e) x ∂sourceLaw d σ) / rareMassScale σ t ≤
      finiteEffort σ R m z at heff
    have h := mul_le_mul_of_nonneg_left ((div_le_iff₀ hP).mp heff) ht.le
    simpa only [Q, mul_assoc, mul_comm (finiteEffort σ R m z) (rareMassScale σ t)] using h
  have hpen' := EReal.coe_ennreal_le_coe_ennreal_iff.mpr hpen
  rw [EReal.coe_ennreal_ofReal, max_eq_left hB₀] at hpen'
  change modeGain σ ε t H β p e S ≤ ((Q * finiteGain σ ε R m z w : ℝ) : EReal)
  unfold modeGain
  refine (EReal.sub_le_sub (EReal.coe_le_coe_iff.mpr heff') hpen').trans_eq ?_
  rw [← EReal.coe_sub]
  congr 1
  unfold finiteGain B
  ring

#print axioms modeGain_le_finiteGain

end
end Journal.ModeUpper
