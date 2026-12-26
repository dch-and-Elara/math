import GeneralSteering.Offers
import Mathlib.Data.List.FinRange

namespace Journal.GeneralSteering

open Journal.Gaussian MeasureTheory Set

set_option maxRecDepth 4096
set_option maxHeartbeats 600000

variable {n N : ℕ}

private def precedes {d : ℕ} (center : (Fin N) → Signal d) (y : Signal d) (i j : (Fin N)) : Prop :=
  dist y (center i) < dist y (center j) ∨ (dist y (center i) = dist y (center j) ∧ i ≤ j)

private theorem precedes_trans {d : ℕ} (center : (Fin N) → Signal d) (y : Signal d) (i j k : (Fin N))
    (h₁ : precedes center y i j) (h₂ : precedes center y j k) : precedes center y i k := by
  rcases h₁ with h | ⟨h, hij⟩ <;> rcases h₂ with h' | ⟨h', hjk⟩
  · exact Or.inl (h.trans h')
  · exact Or.inl (h.trans_le h'.le)
  · exact Or.inl (h.le.trans_lt h')
  · exact Or.inr ⟨h.trans h', hij.trans hjk⟩

private theorem precedes_total {d : ℕ} (center : (Fin N) → Signal d) (y : Signal d) (i j : (Fin N)) :
    precedes center y i j ∨ precedes center y j i := by
  rcases lt_trichotomy (dist y (center i)) (dist y (center j)) with h | h | h
  · exact Or.inl (Or.inl h)
  · exact (le_total i j).elim (fun hij => Or.inl (Or.inr ⟨h, hij⟩))
      (fun hji => Or.inr (Or.inr ⟨h.symm, hji⟩))
  · exact Or.inr (Or.inl h)

private noncomputable def profile {d : ℕ} (center : (Fin N) → Signal d) (r : ℝ) (y : Signal d) :
    ((Fin N) → Bool) × ((Fin N) → (Fin N) → Bool) := by
  classical
  exact (fun i => decide (dist y (center i) < r), fun i j => decide (precedes center y i j))

private def candidateList (p : ((Fin N) → Bool) × ((Fin N) → (Fin N) → Bool)) : List (Fin N) :=
  ((List.ofFn id).filter p.1).mergeSort p.2

/-- The open candidate ball and distance order of §3, with ties broken by the
label index. Greedy projection compatibility is applied after this ordering. -/
noncomputable def nearestCandidates {d : ℕ} (center : (Fin N) → Signal d) (r : ℝ)
    (y : Signal d) : List (Fin N) := candidateList (profile center r y)

theorem nearestCandidates_mem {d : ℕ} (center : (Fin N) → Signal d) (r : ℝ)
    (y : Signal d) (i : (Fin N)) : i ∈ nearestCandidates center r y ↔ dist y (center i) < r := by
  classical
  simp only [nearestCandidates, candidateList, List.mem_mergeSort, List.mem_filter, profile, decide_eq_true_eq]
  exact ⟨And.right, fun h => ⟨List.mem_ofFn.mpr ⟨i, rfl⟩, h⟩⟩

theorem nearestCandidates_ordered {d : ℕ} (center : (Fin N) → Signal d) (r : ℝ) (y : Signal d) :
    (nearestCandidates center r y).Pairwise (fun i j =>
      dist y (center i) < dist y (center j) ∨ (dist y (center i) = dist y (center j) ∧ i ≤ j)) := by
  classical
  have ht (i j k : (Fin N)) : (profile center r y).2 i j → (profile center r y).2 j k →
      (profile center r y).2 i k := by
    simpa only [profile, decide_eq_true_eq] using precedes_trans center y i j k
  have hl (i j : (Fin N)) : (profile center r y).2 i j || (profile center r y).2 j i := by
    simpa only [profile, Bool.or_eq_true, decide_eq_true_eq] using precedes_total center y i j
  have hs := List.pairwise_mergeSort ht hl ((List.ofFn id).filter (profile center r y).1)
  change (nearestCandidates center r y).Pairwise (fun i j => ((profile center r y).2 i j : Prop)) at hs
  refine hs.imp (fun {i j} h => ?_)
  change precedes center y i j
  exact of_decide_eq_true (show decide (precedes center y i j) = true from h)

private theorem profile_measurable {d : ℕ} (center : (Fin N) → Signal d) (r : ℝ) :
    Measurable (profile center r) := by
  classical
  have hd (i : (Fin N)) : Measurable (fun y : Signal d => dist y (center i)) :=
    (continuous_id.dist continuous_const).measurable
  apply Measurable.prodMk
  · apply Measurable.of_eval
    intro i
    apply measurable_to_bool
    change MeasurableSet {y : Signal d | decide (dist y (center i) < r) = true}
    rw [show {y : Signal d | decide (dist y (center i) < r) = true} = {y | dist y (center i) < r} by
      ext y
      change (decide (dist y (center i) < r) = true) ↔ dist y (center i) < r
      exact decide_eq_true_iff]
    exact measurableSet_lt (hd i) (measurable_const (a := r))
  · apply Measurable.of_eval
    intro i
    apply Measurable.of_eval
    intro j
    have hp : MeasurableSet {y | precedes center y i j} := by
      by_cases h : i ≤ j
      · rw [show {y | precedes center y i j} =
          {y | dist y (center i) < dist y (center j)} ∪ {y | dist y (center i) = dist y (center j)} by
          ext y; simp [precedes, h]]
        exact (measurableSet_lt (hd i) (hd j)).union (measurableSet_eq_fun (hd i) (hd j))
      · simpa [precedes, h] using measurableSet_lt (hd i) (hd j)
    apply measurable_to_bool
    change MeasurableSet {y : Signal d | decide (precedes center y i j) = true}
    rw [show {y : Signal d | decide (precedes center y i j) = true} = {y | precedes center y i j} by
      ext y
      change (decide (precedes center y i j) = true) ↔ precedes center y i j
      exact decide_eq_true_iff]
    exact hp

theorem nearestCandidates_measurable {d : ℕ} (center : (Fin N) → Signal d) (r : ℝ) (l : List (Fin N)) :
    MeasurableSet {y | nearestCandidates center r y = l} :=
  profile_measurable center r (Set.to_countable {p | candidateList p = l}).measurableSet

/-- The nearest-first schedule for arbitrary centers and any finite steering data. -/
noncomputable def nearestOffers {d : ℕ} (D : SteeringData n N) (center : Fin N → Signal d) (r : ℝ) :
    OfferSchedule D (Signal d) :=
  OfferSchedule.ofCandidates D (nearestCandidates center r) (nearestCandidates_measurable center r)

theorem nearestOffers_inside {d : ℕ} (D : SteeringData n N) (center : Fin N → Signal d)
    (r : ℝ) {y : Signal d} {i : Fin N} (hi : i ∈ (nearestOffers D center r).labels y) :
    dist y (center i) < r :=
  (nearestCandidates_mem center r y i).mp (greedy_mem_candidates D hi)

/-- A missed label either lies outside the open candidate ball, or was
blocked by a distinct offered label at no greater distance. -/
theorem nearestOffers_missed {d : ℕ} (D : SteeringData n N) (center : Fin N → Signal d)
    (r : ℝ) {y : Signal d} {i : Fin N} (hi : i ∉ (nearestOffers D center r).labels y) :
    r ≤ dist y (center i) ∨ ∃ j ∈ (nearestOffers D center r).labels y,
      j ≠ i ∧ dist y (center j) ≤ dist y (center i) ∧ D.projector i * D.projector j ≠ 0 := by
  rcases OfferSchedule.rejected D (nearestCandidates center r)
      (nearestCandidates_measurable center r) hi with hm | ⟨pre, post, j, hl, hp, hj, hne, hprod⟩
  · exact Or.inl (le_of_not_gt fun h => hm ((nearestCandidates_mem center r y i).2 h))
  · have hsorted := nearestCandidates_ordered center r y
    rw [hl, List.pairwise_append] at hsorted
    have horder := hsorted.2.2 j (greedy_mem_candidates D hp) i (List.mem_cons_self ..)
    exact Or.inr ⟨j, hj, hne.symm, horder.elim le_of_lt (fun h => h.1.le), hprod⟩

/-- Under the paper's orthogonality condition on leading centers, a
blocking label is separated by at least two in leading coordinates. -/
theorem nearestOffers_missed_leading {d : ℕ} (D : SteeringData n N)
    (center leading : Fin N → Signal d) (r : ℝ)
    (hclose : ∀ i j, i ≠ j → dist (leading i) (leading j) < 2 →
      D.projector i * D.projector j = 0)
    {y : Signal d} {i : Fin N} (hi : i ∉ (nearestOffers D center r).labels y) :
    r ≤ dist y (center i) ∨ ∃ j ∈ (nearestOffers D center r).labels y,
      j ≠ i ∧ dist y (center j) ≤ dist y (center i) ∧ 2 ≤ dist (leading i) (leading j) := by
  rcases nearestOffers_missed D center r hi with h | ⟨j, hj, hne, hdist, hprod⟩
  · exact Or.inl h
  · exact Or.inr ⟨j, hj, hne, hdist, le_of_not_gt (fun hd => hprod (hclose i j hne.symm hd))⟩

#print axioms nearestCandidates_mem
#print axioms nearestCandidates_ordered
#print axioms nearestCandidates_measurable
#print axioms nearestOffers_missed
#print axioms nearestOffers_missed_leading

end Journal.GeneralSteering
