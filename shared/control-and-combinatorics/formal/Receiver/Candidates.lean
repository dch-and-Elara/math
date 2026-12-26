import Receiver.Tracking
import Mathlib.Data.List.FinRange

namespace Journal.Receiver

open Journal.Gaussian MeasureTheory Set

set_option maxRecDepth 4096
set_option maxHeartbeats 600000

private def precedes {d : ℕ} (center : Label → Signal d) (y : Signal d) (i j : Label) : Prop :=
  dist y (center i) < dist y (center j) ∨ (dist y (center i) = dist y (center j) ∧ i ≤ j)

private theorem precedes_trans {d : ℕ} (center : Label → Signal d) (y : Signal d) (i j k : Label)
    (h₁ : precedes center y i j) (h₂ : precedes center y j k) : precedes center y i k := by
  rcases h₁ with h | ⟨h, hij⟩ <;> rcases h₂ with h' | ⟨h', hjk⟩
  · exact Or.inl (h.trans h')
  · exact Or.inl (h.trans_le h'.le)
  · exact Or.inl (h.le.trans_lt h')
  · exact Or.inr ⟨h.trans h', hij.trans hjk⟩

private theorem precedes_total {d : ℕ} (center : Label → Signal d) (y : Signal d) (i j : Label) :
    precedes center y i j ∨ precedes center y j i := by
  rcases lt_trichotomy (dist y (center i)) (dist y (center j)) with h | h | h
  · exact Or.inl (Or.inl h)
  · exact (le_total i j).elim (fun hij => Or.inl (Or.inr ⟨h, hij⟩))
      (fun hji => Or.inr (Or.inr ⟨h.symm, hji⟩))
  · exact Or.inr (Or.inl h)

private noncomputable def profile {d : ℕ} (center : Label → Signal d) (r : ℝ) (y : Signal d) :
    (Label → Bool) × (Label → Label → Bool) := by
  classical
  exact (fun i => decide (dist y (center i) < r), fun i j => decide (precedes center y i j))

private def candidateList (p : (Label → Bool) × (Label → Label → Bool)) : List Label :=
  ((List.ofFn id).filter p.1).mergeSort p.2

/-- The open candidate ball and distance order of §3, with ties broken by the
label index. Greedy projection compatibility is applied after this ordering. -/
noncomputable def nearestCandidates {d : ℕ} (center : Label → Signal d) (r : ℝ)
    (y : Signal d) : List Label := candidateList (profile center r y)

theorem nearestCandidates_mem {d : ℕ} (center : Label → Signal d) (r : ℝ)
    (y : Signal d) (i : Label) : i ∈ nearestCandidates center r y ↔ dist y (center i) < r := by
  classical
  simp only [nearestCandidates, candidateList, List.mem_mergeSort, List.mem_filter, profile, decide_eq_true_eq]
  exact ⟨And.right, fun h => ⟨List.mem_ofFn.mpr ⟨i, rfl⟩, h⟩⟩

theorem nearestCandidates_ordered {d : ℕ} (center : Label → Signal d) (r : ℝ) (y : Signal d) :
    (nearestCandidates center r y).Pairwise (fun i j =>
      dist y (center i) < dist y (center j) ∨ (dist y (center i) = dist y (center j) ∧ i ≤ j)) := by
  classical
  have ht (i j k : Label) : (profile center r y).2 i j → (profile center r y).2 j k →
      (profile center r y).2 i k := by
    simpa only [profile, decide_eq_true_eq] using precedes_trans center y i j k
  have hl (i j : Label) : (profile center r y).2 i j || (profile center r y).2 j i := by
    simpa only [profile, Bool.or_eq_true, decide_eq_true_eq] using precedes_total center y i j
  have hs := List.pairwise_mergeSort ht hl ((List.ofFn id).filter (profile center r y).1)
  change (nearestCandidates center r y).Pairwise (fun i j => ((profile center r y).2 i j : Prop)) at hs
  refine hs.imp (fun {i j} h => ?_)
  change precedes center y i j
  exact of_decide_eq_true (show decide (precedes center y i j) = true from h)

private theorem profile_measurable {d : ℕ} (center : Label → Signal d) (r : ℝ) :
    Measurable (profile center r) := by
  classical
  have hd (i : Label) : Measurable (fun y : Signal d => dist y (center i)) :=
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

theorem nearestCandidates_measurable {d : ℕ} (center : Label → Signal d) (r : ℝ) (l : List Label) :
    MeasurableSet {y | nearestCandidates center r y = l} :=
  profile_measurable center r (Set.to_countable {p | candidateList p = l}).measurableSet

/-- The paper's nearest-first schedule, as an argument to the Born policy. -/
noncomputable def nearestOffers {d : ℕ} (center : Label → Signal d) (r : ℝ) : OfferSchedule (Signal d) :=
  OfferSchedule.ofCandidates (nearestCandidates center r) (nearestCandidates_measurable center r)

theorem nearestOffers_inside {d : ℕ} (center : Label → Signal d) (r : ℝ) {y : Signal d} {i : Label}
    (hi : i ∈ (nearestOffers center r).labels y) : dist y (center i) < r :=
  (nearestCandidates_mem center r y i).mp (greedy_mem_candidates hi)

/-- A missed label either lies outside the open detection ball or conflicts
with an already offered label at a no greater distance. -/
theorem nearestOffers_missed {d : ℕ} (center : Label → Signal d) (r : ℝ) {y : Signal d} {i : Label}
    (hi : i ∉ (nearestOffers center r).labels y) :
    r ≤ dist y (center i) ∨
      ∃ j ≠ i, dist y (center j) ≤ dist y (center i) ∧ projector i * projector j ≠ 0 := by
  by_cases hr : dist y (center i) < r
  · right
    obtain ⟨pre, post, hlist⟩ := List.append_of_mem ((nearestCandidates_mem center r y i).mpr hr)
    have hmiss : i ∉ greedy (pre ++ i :: post) := by
      change i ∉ greedy (nearestCandidates center r y) at hi
      rwa [← hlist]
    obtain ⟨j, hj, hne, horth⟩ := greedy_rejected hmiss
    have hsorted := nearestCandidates_ordered center r y
    rw [hlist, List.pairwise_append] at hsorted
    have hjpre : j ∈ pre := greedy_mem_candidates hj
    have horder := hsorted.2.2 j hjpre i (List.mem_cons_self ..)
    exact ⟨j, hne.symm, horder.elim le_of_lt (fun h => h.1.le), horth⟩
  · exact Or.inl (le_of_not_gt hr)

#print axioms nearestCandidates_ordered
#print axioms nearestCandidates_measurable
#print axioms nearestOffers_inside
#print axioms nearestOffers_missed

end Journal.Receiver
