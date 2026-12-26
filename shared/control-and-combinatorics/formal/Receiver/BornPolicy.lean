import Receiver.Offers
import Gaussian.QuantumBornKernel

namespace Journal.Receiver

open Journal.Gaussian MeasureTheory MeasureTheory.VectorMeasure Set Matrix
open scoped BigOperators ENNReal ComplexOrder Matrix Matrix.Norms.Elementwise

set_option maxRecDepth 4096
set_option maxHeartbeats 600000

instance : MeasurableSpace Outcome := ⊤
instance : MeasurableSingletonClass Outcome := ⟨fun _ => trivial⟩

private noncomputable def picked (states : Label → Q) : Outcome → Q
  | none => 0
  | some i => states i

private noncomputable def selectedEffects (total : Q) (states : Label → Q)
    (mode : Outcome) : Outcome → Q
  | none => total - picked states mode
  | some i => if mode = some i then states i else 0

noncomputable def aliceState (mode : Outcome) : Outcome → Q := selectedEffects rho activeState mode

noncomputable def alicePOVM (mode : Outcome) : Outcome → Q := selectedEffects 1 senderEffect mode

private theorem selectedEffects_total (total : Q) (states : Label → Q) (mode : Outcome) :
    (∑ j : Outcome, selectedEffects total states mode j) = total := by
  classical
  rw [Fintype.sum_option]
  cases mode with
  | none => simp [selectedEffects, picked]
  | some i =>
    simp only [selectedEffects, picked, Option.some.injEq]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [Ne.symm hj]
    · simp

@[simp] theorem aliceState_total (mode : Outcome) : (∑ o : Outcome, aliceState mode o) = rho :=
  selectedEffects_total rho activeState mode

theorem alicePOVM_total (mode : Outcome) : (∑ o : Outcome, alicePOVM mode o) = 1 :=
  selectedEffects_total 1 senderEffect mode

private theorem selectedEffects_positive {total : Q} {states : Label → Q}
    (hTotal : total.PosSemidef) (hp : ∀ i, (states i).PosSemidef)
    (hc : ∀ i, (total - states i).PosSemidef) (mode o : Outcome) :
    (selectedEffects total states mode o).PosSemidef := by
  cases o with
  | none => cases mode with
    | none => simpa [selectedEffects, picked] using hTotal
    | some i => exact hc i
  | some i =>
    by_cases hi : mode = some i
    · simpa [selectedEffects, hi] using hp i
    · simpa [selectedEffects, hi] using (Matrix.PosSemidef.zero : (0 : Q).PosSemidef)

theorem aliceState_positive (mode o : Outcome) : (aliceState mode o).PosSemidef :=
  selectedEffects_positive rho_posDef.posSemidef activeState_positive inactiveState_positive mode o

theorem alicePOVM_positive (mode o : Outcome) : (alicePOVM mode o).PosSemidef :=
  selectedEffects_positive Matrix.PosSemidef.one senderEffect_positive senderEffect_complement_positive mode o

private theorem purification_right : purification * purificationᴴ = rho := by
  have h : purificationᴴ = purification := by
    rw [purification, complexify_conjTranspose]
    exact congrArg complexify Cell.amplitude_transpose
  simpa only [h] using purification_reduced

theorem aliceState_purification (mode o : Outcome) :
    purification * (alicePOVM mode o)ᵀ * purificationᴴ = aliceState mode o := by
  cases o with
  | none => cases mode with
    | none => simpa [alicePOVM, aliceState, selectedEffects, picked] using purification_right
    | some i => exact inactiveState_from_pure i
  | some i =>
    by_cases hi : mode = some i
    · simpa [alicePOVM, aliceState, selectedEffects, hi] using activeState_from_pure i
    · simp [alicePOVM, aliceState, selectedEffects, hi]

@[simp] theorem alice_active (i : Label) : aliceState (some i) (some i) = activeState i := by
  simp [aliceState, selectedEffects]

@[simp] theorem alice_inactive (i : Label) : aliceState (some i) none = rho - activeState i := rfl

@[simp] theorem alice_no_mode : aliceState none none = rho := by
  simp [aliceState, selectedEffects, picked]

theorem alice_active_if (m : Outcome) (i : Label) :
    aliceState m (some i) = if m = some i then activeState i else 0 := rfl

/-- Actions are indexed by the latent outcome. Different outcomes may induce the same action. -/
structure LocalActions (d : ℕ) where
  action : Outcome → Signal d → Signal d
  measurable_action : ∀ o, Measurable (action o)

structure Sender (d : ℕ) extends LocalActions d where
  mode : Signal d → Outcome
  measurable_mode : Measurable mode

private noncomputable def atoms {d : ℕ} (act : LocalActions d) (coeff : Signal d → Outcome → Q)
    (x : Signal d) : VectorMeasure (Signal d) Q :=
  ∑ o : Outcome, VectorMeasure.dirac (act.action o x) (coeff x o)

private theorem atoms_apply {d : ℕ} (act : LocalActions d) (coeff : Signal d → Outcome → Q)
    (x : Signal d) {A : Set (Signal d)} (hA : MeasurableSet A) :
    atoms act coeff x A = ∑ o : Outcome, A.indicator (fun _ => coeff x o) (act.action o x) := by
  classical
  unfold atoms
  induction (Finset.univ : Finset Outcome) using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj, add_apply, ih]
    by_cases hm : act.action j x ∈ A <;> simp [hm, hA]

private theorem positive_sum {ι : Type*} (s : Finset ι) (f : ι → Q)
    (h : ∀ i, (f i).PosSemidef) : (∑ i ∈ s, f i).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Matrix.PosSemidef.zero : (0 : Q).PosSemidef)
  | insert i s hi ih => rw [Finset.sum_insert hi]; exact (h i).add ih

private noncomputable def atomicOperator {d : ℕ} (act : LocalActions d)
    (coeff : Signal d → Outcome → Q) (hp : ∀ x o, (coeff x o).PosSemidef)
    (hm : ∀ o, Measurable (fun x => coeff x o)) : LocalOperatorMeasure d 5 where
  outcome := atoms act coeff
  positive := by
    intro x A hA
    rw [atoms_apply act coeff x hA]
    apply positive_sum
    intro i
    by_cases hi : act.action i x ∈ A
    · simpa [hi] using hp x i
    · simpa [hi] using (Matrix.PosSemidef.zero : (0 : Q).PosSemidef)
  measurable_eval := by
    intro A hA
    simp_rw [atoms_apply act coeff _ hA]
    apply Measurable.of_eval_matrix
    intro i j
    simp only [Matrix.sum_apply]
    apply Finset.measurable_fun_sum
    intro o _
    have he (x : Signal d) : (A.indicator (fun _ => coeff x o) (act.action o x)) i j =
        ((act.action o) ⁻¹' A).indicator (fun v => coeff v o i j) x := by
      by_cases h : act.action o x ∈ A <;> simp [h]
    simp_rw [he]
    exact ((hm o).eval_matrix (i := i) (j := j)).indicator (act.measurable_action o hA)

/-- The local operator measures on the physical action space, with total
receiver density `rho` and a projective Bob measurement for every observation. -/
noncomputable def measurements {d : ℕ} (sender : Sender d) (offers : OfferSchedule (Signal d))
    (receiver : LocalActions d) : FiniteQuantumMeasurements d 5 where
  rho := rho
  rho_positive := rho_posDef.posSemidef
  rho_trace := rho_trace
  alice := atomicOperator sender.toLocalActions (fun x => aliceState (sender.mode x))
    (fun x => aliceState_positive (sender.mode x))
    (fun o => (measurable_of_countable (fun m => aliceState m o)).comp sender.measurable_mode)
  bob := atomicOperator receiver (fun y => bobEffect (offers.labels y))
    (fun y => bobEffect_positive (offers.orthogonal y))
    (fun o => (measurable_of_countable (fun s => bobEffect s o)).comp offers.measurable_labels)
  alice_total := by
    intro x
    change atoms sender.toLocalActions (fun z => aliceState (sender.mode z)) x univ = rho
    rw [atoms_apply _ _ _ MeasurableSet.univ]
    simp only [Set.indicator_univ, aliceState_total]
  bob_total := by
    intro y
    change atoms receiver (fun z => bobEffect (offers.labels z)) y univ = 1
    rw [atoms_apply _ _ _ MeasurableSet.univ]
    simp only [Set.indicator_univ, bobEffect_total]

/-- The physical policy comes from the original measurable Born-kernel constructor. -/
noncomputable def policy {d : ℕ} (sender : Sender d) (offers : OfferSchedule (Signal d))
    (receiver : LocalActions d) : FiniteQuantumPolicy d 5 :=
  (measurements sender offers receiver).toPolicy

@[simp] theorem policy_rho {d : ℕ} (sender : Sender d) (offers : OfferSchedule (Signal d))
    (receiver : LocalActions d) : (policy sender offers receiver).rho = rho := rfl

theorem alice_eval {d : ℕ} (sender : Sender d) (offers : OfferSchedule (Signal d))
    (receiver : LocalActions d) (x : Signal d) {A : Set (Signal d)} (hA : MeasurableSet A) :
    (policy sender offers receiver).alice.outcome x A =
      ∑ o : Outcome, A.indicator (fun _ => aliceState (sender.mode x) o) (sender.action o x) := by
  change atoms sender.toLocalActions (fun z => aliceState (sender.mode z)) x A = _
  exact atoms_apply sender.toLocalActions (fun z => aliceState (sender.mode z)) x hA

theorem bob_eval {d : ℕ} (sender : Sender d) (offers : OfferSchedule (Signal d))
    (receiver : LocalActions d) (y : Signal d) {B : Set (Signal d)} (hB : MeasurableSet B) :
    (policy sender offers receiver).bob.outcome y B =
      ∑ o : Outcome, B.indicator (fun _ => bobEffect (offers.labels y) o) (receiver.action o y) := by
  change atoms receiver (fun z => bobEffect (offers.labels z)) y B = _
  exact atoms_apply receiver (fun z => bobEffect (offers.labels z)) y hB

/-- The joint probability of a latent sender and receiver outcome, before
coalescing any labels that yield the same physical action. -/
noncomputable def bornWeight (mode : Outcome) (s : Finset Label) (u v : Outcome) : ℝ :=
  (aliceState mode u * bobEffect s v).trace.re

theorem bornWeight_nonneg {s : Finset Label} (h : OrthogonalOffers s) (mode u v : Outcome) :
    0 ≤ bornWeight mode s u v :=
  bornPairing_nonneg (aliceState_positive mode u) (bobEffect_positive h v)

theorem bornWeight_row (mode : Outcome) (s : Finset Label) (u : Outcome) :
    (∑ v : Outcome, bornWeight mode s u v) = (aliceState mode u).trace.re := by
  simp only [bornWeight, ← Complex.re_sum, ← Matrix.trace_sum, ← Finset.mul_sum, bobEffect_total, mul_one]

theorem bornWeight_column (mode : Outcome) (s : Finset Label) (v : Outcome) :
    (∑ u : Outcome, bornWeight mode s u v) = (rho * bobEffect s v).trace.re := by
  simp only [bornWeight, ← Complex.re_sum, ← Matrix.trace_sum, ← Finset.sum_mul, aliceState_total]

theorem active_probability (s : Finset Label) (i : Label) :
    (∑ v : Outcome, bornWeight (some i) s (some i) v) = Cell.activationWeight := by
  rw [bornWeight_row, alice_active, active_trace]

theorem offered_probability (mode : Outcome) {s : Finset Label} {j : Label} (hj : j ∈ s) :
    (∑ u : Outcome, bornWeight mode s u (some j)) = Cell.receiverWeight := by
  rw [bornWeight_column, offered_marginal hj]

theorem match_probability {s : Finset Label} {i : Label} (hi : i ∈ s) :
    bornWeight (some i) s (some i) (some i) = Cell.activationWeight := by
  rw [bornWeight, alice_active, active_mul_bobEffect_same hi, active_trace]

theorem match_given_activation {s : Finset Label} {i : Label} (hi : i ∈ s) :
    bornWeight (some i) s (some i) (some i) /
      (∑ v : Outcome, bornWeight (some i) s (some i) v) = 1 := by
  rw [match_probability hi, active_probability, div_self Cell.activationWeight_pos.ne']

theorem active_other_probability {s : Finset Label} (h : OrthogonalOffers s)
    {i : Label} (hi : i ∈ s) {v : Outcome} (hv : v ≠ some i) :
    bornWeight (some i) s (some i) v = 0 := by
  simp [bornWeight, active_mul_bobEffect_other h hi hv]

theorem inactive_match_probability {s : Finset Label} {i : Label} (hi : i ∈ s) :
    bornWeight (some i) s none (some i) = Cell.receiverWeight - Cell.activationWeight := by
  simp [bornWeight, Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re, offered_marginal hi,
    active_mul_bobEffect_same hi]

#print axioms measurements
#print axioms policy
#print axioms aliceState_purification
#print axioms match_probability
#print axioms active_other_probability
#print axioms inactive_match_probability

end Journal.Receiver
