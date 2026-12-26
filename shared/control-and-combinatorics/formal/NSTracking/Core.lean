import Fractional.Admissibility
import ClassicalAchieve.Tracking

namespace Journal.NSGain.Core

open Journal.Gaussian Journal.Fractional MeasureTheory Set
open Journal.ClassicalAchieve (atom atom_measurable)
open scoped BigOperators ENNReal

set_option maxRecDepth 4096
set_option maxHeartbeats 800000

noncomputable def tracking {d : ℕ} (σ : ℝ) (p : NonSignalingPolicy d) : ℝ≥0∞ :=
  ∫⁻ q, ENNReal.ofReal (‖q.2.1 - q.2.2‖ ^ 2) ∂actualLaw σ p

noncomputable def sourceMass {d n : ℕ} (σ : ℝ) (src : SourceRule d n) (i : Fin n) : ℝ :=
  (sourceLaw d σ).real {x | src.mode x = some i}

def offerSet {d n : ℕ} {w : Weights n} (s : Schedule d n w) (i : Fin n) : Set (Signal d) :=
  {y | i ∈ s.offers y}

theorem offerSet_measurable {d n : ℕ} {w : Weights n} (s : Schedule d n w) (i : Fin n) :
    MeasurableSet (offerSet s i) := s.measurable_offers (measurableSet_mem_finset i)

noncomputable def recProb {d n : ℕ} {w : Weights n} (s : Schedule d n w) (y : Signal d) (v : Outcome n) : ℝ≥0∞ :=
  ENNReal.ofReal (receiverMass w (s.offers y) v)

theorem recProb_measurable {d n : ℕ} {w : Weights n} (s : Schedule d n w) (v : Outcome n) :
    Measurable (fun y => recProb s y v) :=
  (measurable_of_countable (fun S => ENNReal.ofReal (receiverMass w S v))).comp s.measurable_offers

theorem recProb_total {d n : ℕ} {w : Weights n} (s : Schedule d n w) (y : Signal d) :
    ∑ v : Outcome n, recProb s y v = 1 := by
  unfold recProb
  rw [← ENNReal.ofReal_sum_of_nonneg (fun v _ => receiverMass_nonneg w (s.capacity y) v), receiverMass_total]
  simp

noncomputable def affineAt {d : ℕ} (σ α : ℝ) (y v : Signal d) : ℝ≥0∞ :=
  ∫⁻ x, atom y (α • x) v ∂sourceLaw d σ

/-- Conditional receiver loss density on an active label, with the likelihood
of that plateau. Rejected labels use the entire receiver marginal. -/
noncomputable def activeLoss {d n : ℕ} {w : Weights n} (s : Schedule d n w) (c : Fin n → Signal d)
    (b : Actions d n) (i : Fin n) (y : Signal d) : ℝ≥0∞ :=
  if i ∈ s.offers y then atom y (c i) (b.action (some i) y)
  else ∑ v : Outcome n, recProb s y v * atom y (c i) (b.action v y)

theorem activeLoss_measurable {d n : ℕ} {w : Weights n} (s : Schedule d n w) (c : Fin n → Signal d)
    (b : Actions d n) (i : Fin n) : Measurable (activeLoss s c b i) := by
  unfold activeLoss
  refine Measurable.ite (offerSet_measurable s i)
    (atom_measurable measurable_id measurable_const (b.measurable_action (some i))) ?_
  exact Finset.measurable_fun_sum _ (fun v _ => (recProb_measurable s v).mul
    (atom_measurable measurable_id measurable_const (b.measurable_action v)))

private theorem active_row {d n : ℕ} {w : Weights n} (src : SourceRule d n) (s : Schedule d n w)
    (c : Fin n → Signal d) (b : Actions d n) (i : Fin n) (x y : Signal d) :
    (∑ v : Outcome n, jointWeight src s (x, y) (some i) v * atom y (c i) (b.action v y)) =
      ({x | src.mode x = some i} : Set (Signal d)).indicator
        (fun _ => ENNReal.ofReal (w.mass i) * activeLoss s c b i y) x := by
  classical
  by_cases hm : src.mode x = some i
  · rw [indicator_of_mem (show x ∈ {x | src.mode x = some i} from hm)]
    by_cases hi : i ∈ s.offers y
    · simp_rw [jointWeight_matched src s hm hi]
      rw [Finset.sum_eq_single (some i)]
      · simp [activeLoss, hi]
      · intro v _ hv; simp [hv]
      · simp
    · simp_rw [jointWeight_independent src s hm hi, hm, senderMass_active, mul_assoc]
      rw [← Finset.mul_sum]
      simp [activeLoss, hi, recProb]
  · rw [indicator_of_notMem (show x ∉ {x | src.mode x = some i} from hm)]
    have hz : ∑ v : Outcome n, jointWeight src s (x, y) (some i) v = 0 := by
      rw [jointWeight_sender]
      cases hh : src.mode x with
      | none => simp
      | some j =>
        have hne : i ≠ j := fun he => hm (he ▸ hh)
        rw [senderMass_only_trigger w hne, ENNReal.ofReal_zero]
    refine Finset.sum_eq_zero (fun v hv => ?_)
    have hv0 := (Finset.single_le_sum (f := fun j : Outcome n => jointWeight src s (x, y) (some i) j)
      (fun _ _ => zero_le) hv).trans_eq hz
    rw [le_antisymm hv0 zero_le, zero_mul]

private noncomputable def rawTrackAt {d n : ℕ} {w : Weights n} (src : SourceRule d n) (s : Schedule d n w)
    (a b : Actions d n) (x y : Signal d) : ℝ≥0∞ :=
  ∑ u : Outcome n, ∑ v : Outcome n, jointWeight src s (x, y) u v *
    atom y (a.action u x) (b.action v y)

private theorem rawTrackAt_measurable {d n : ℕ} {w : Weights n} (src : SourceRule d n) (s : Schedule d n w)
    (a b : Actions d n) : Measurable (fun xy : Signal d × Signal d => rawTrackAt src s a b xy.1 xy.2) :=
  Finset.measurable_fun_sum _ (fun u _ => Finset.measurable_fun_sum _ (fun v _ =>
    (jointWeight_measurable src s u v).mul (atom_measurable measurable_snd
      ((a.measurable_action u).comp measurable_fst) ((b.measurable_action v).comp measurable_snd))))

private theorem tracking_observation {d n : ℕ} (σ : ℝ) {w : Weights n} (src : SourceRule d n)
    (s : Schedule d n w) (a b : Actions d n) :
    tracking σ (policy src s a b) = ∫⁻ y, ∫⁻ x, rawTrackAt src s a b x y ∂sourceLaw d σ := by
  unfold tracking
  rw [Journal.Fractional.actualLaw_lintegral σ src s a b (by fun_prop)]
  exact lintegral_lintegral_swap (rawTrackAt_measurable src s a b).aemeasurable

noncomputable def observationBound {d n : ℕ} (σ α : ℝ) {w : Weights n} (src : SourceRule d n)
    (s : Schedule d n w) (c : Fin n → Signal d) (b : Actions d n) (y : Signal d) : ℝ≥0∞ :=
  (∑ v : Outcome n, recProb s y v * affineAt σ α y (b.action v y)) +
    ∑ i : Fin n, ENNReal.ofReal (sourceMass σ src i) * ENNReal.ofReal (w.mass i) * activeLoss s c b i y

private theorem rawTrackAt_source_le {d n : ℕ} (σ α : ℝ) {w : Weights n} (src : SourceRule d n)
    (s : Schedule d n w) (c : Fin n → Signal d) (b : Actions d n) (y : Signal d) :
    (∫⁻ x, rawTrackAt src s (plateauActions α c) b x y ∂sourceLaw d σ) ≤ observationBound σ α src s c b y := by
  classical
  let q (v : Outcome n) (x : Signal d) := recProb s y v * atom y (α • x) (b.action v y)
  let g (i : Fin n) (x : Signal d) := ({x | src.mode x = some i} : Set (Signal d)).indicator
    (fun _ => ENNReal.ofReal (w.mass i) * activeLoss s c b i y) x
  have hpt (x : Signal d) : rawTrackAt src s (plateauActions α c) b x y ≤
      (∑ v : Outcome n, q v x) + ∑ i : Fin n, g i x := by
    unfold rawTrackAt
    rw [Fintype.sum_option]
    have ha : ∀ i : Fin n, (plateauActions α c).action (some i) x = c i := fun _ => rfl
    simp_rw [ha, active_row]
    apply add_le_add _ le_rfl
    refine Finset.sum_le_sum (fun v _ => ?_)
    apply mul_le_mul_of_nonneg_right _ zero_le
    change jointWeight src s (x, y) none v ≤ ENNReal.ofReal (receiverMass w (s.offers y) v)
    rw [← jointWeight_receiver src s x y v]
    exact Finset.single_le_sum (f := fun u : Outcome n => jointWeight src s (x, y) u v)
      (fun _ _ => zero_le) (Finset.mem_univ none)
  refine (lintegral_mono hpt).trans_eq ?_
  have ha : Measurable (fun x : Signal d => α • x) := by fun_prop
  have hq (v : Outcome n) : Measurable (q v) :=
    measurable_const.mul (atom_measurable measurable_const ha measurable_const)
  have hg (i : Fin n) : Measurable (g i) := measurable_const.indicator (src.fiber_measurable (some i))
  rw [lintegral_add_left (Finset.measurable_fun_sum _ (fun v _ => hq v)),
    lintegral_finsetSum _ (fun v _ => hq v), lintegral_finsetSum _ (fun i _ => hg i)]
  unfold observationBound
  congr 1
  · exact Finset.sum_congr rfl (fun v _ => lintegral_const_mul _ (atom_measurable measurable_const ha measurable_const))
  · refine Finset.sum_congr rfl (fun i _ => ?_)
    change (∫⁻ x, ({x | src.mode x = some i} : Set (Signal d)).indicator
      (fun _ => ENNReal.ofReal (w.mass i) * activeLoss s c b i y) x ∂sourceLaw d σ) = _
    rw [lintegral_indicator_const (src.fiber_measurable (some i))]
    have hm : ENNReal.ofReal (sourceMass σ src i) = sourceLaw d σ {x | src.mode x = some i} :=
      ENNReal.ofReal_toReal (measure_ne_top _ _)
    rw [hm]
    ac_rfl

/-- Source-integrated upper bound for any measurable fractional schedule and
receiver. The default row is enlarged only to the actual receiver marginal. -/
theorem tracking_le_observationBound {d n : ℕ} (σ α : ℝ) {w : Weights n} (src : SourceRule d n)
    (s : Schedule d n w) (c : Fin n → Signal d) (b : Actions d n) :
    tracking σ (policy src s (plateauActions α c) b) ≤ ∫⁻ y, observationBound σ α src s c b y := by
  rw [tracking_observation]
  exact lintegral_mono (rawTrackAt_source_le σ α src s c b)

#print axioms tracking_le_observationBound

end Journal.NSGain.Core
