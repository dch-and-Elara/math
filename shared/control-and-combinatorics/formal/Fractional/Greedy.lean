import Fractional.Coupling
import Gaussian.GaussianModel
import Mathlib.Data.List.FinRange

namespace Journal.Fractional

open Journal.Gaussian MeasureTheory Set
open scoped BigOperators

set_option maxRecDepth 4096

/-- A candidate is added with its full weight exactly when the new set fits. -/
noncomputable def accept {n : ℕ} (w : Weights n) (s : Finset (Fin n)) (i : Fin n) : Finset (Fin n) :=
  if load w (insert i s) ≤ 1 then insert i s else s

private theorem accept_keeps {n : ℕ} (w : Weights n) (s : Finset (Fin n)) (i : Fin n) :
    s ⊆ accept w s i := by
  unfold accept
  split_ifs
  · exact Finset.subset_insert i s
  · exact Finset.Subset.refl s

private theorem accept_capacity {n : ℕ} (w : Weights n) {s : Finset (Fin n)} (h : load w s ≤ 1)
    (i : Fin n) : load w (accept w s i) ≤ 1 := by
  unfold accept
  split_ifs with hnew
  · exact hnew
  · exact h

private theorem accept_elements {n : ℕ} (w : Weights n) {s : Finset (Fin n)} {i j : Fin n}
    (hj : j ∈ accept w s i) : j ∈ s ∨ j = i := by
  unfold accept at hj
  split_ifs at hj
  · exact (Finset.mem_insert.mp hj).symm
  · exact Or.inl hj

private theorem scan_keeps {n : ℕ} (w : Weights n) (l : List (Fin n)) (s : Finset (Fin n)) :
    s ⊆ l.foldl (accept w) s := by
  induction l generalizing s with
  | nil => exact Finset.Subset.refl s
  | cons i l ih =>
    rw [List.foldl_cons]
    exact (accept_keeps w s i).trans (ih (accept w s i))

private theorem scan_capacity {n : ℕ} (w : Weights n) (l : List (Fin n)) (s : Finset (Fin n))
    (h : load w s ≤ 1) : load w (l.foldl (accept w) s) ≤ 1 := by
  induction l generalizing s with
  | nil => exact h
  | cons i l ih => rw [List.foldl_cons]; exact ih (accept w s i) (accept_capacity w h i)

private theorem scan_elements {n : ℕ} (w : Weights n) (l : List (Fin n)) (s : Finset (Fin n))
    (j : Fin n) (hj : j ∈ l.foldl (accept w) s) : j ∈ s ∨ j ∈ l := by
  induction l generalizing s with
  | nil => exact Or.inl hj
  | cons i l ih =>
    rw [List.foldl_cons] at hj
    rcases ih (accept w s i) hj with h | h
    · rcases accept_elements w h with h | h
      · exact Or.inl h
      · exact Or.inr (List.mem_cons.mpr (Or.inl h))
    · exact Or.inr (List.mem_cons_of_mem i h)

noncomputable def greedy {n : ℕ} (w : Weights n) (l : List (Fin n)) : Finset (Fin n) :=
  l.foldl (accept w) ∅

theorem greedy_capacity {n : ℕ} (w : Weights n) (l : List (Fin n)) : load w (greedy w l) ≤ 1 :=
  scan_capacity w l ∅ (by simp [load])

theorem greedy_mem_candidates {n : ℕ} (w : Weights n) {l : List (Fin n)} {i : Fin n}
    (hi : i ∈ greedy w l) : i ∈ l := by
  simpa [greedy] using scan_elements w l ∅ i hi

/-- If `i` occurs in the candidate list but is absent from the final offers,
the accepted prefix is already too heavy to add it. -/
theorem greedy_rejected {n : ℕ} (w : Weights n) {pre post : List (Fin n)} {i : Fin n}
    (hi : i ∉ greedy w (pre ++ i :: post)) :
    greedy w pre ⊆ greedy w (pre ++ i :: post) ∧
      i ∉ greedy w pre ∧ 1 < load w (insert i (greedy w pre)) := by
  have he : greedy w (pre ++ i :: post) = post.foldl (accept w) (accept w (greedy w pre) i) := by
    simp only [greedy, List.foldl_append, List.foldl_cons]
  have hstep : accept w (greedy w pre) i ⊆ greedy w (pre ++ i :: post) :=
    he.symm ▸ scan_keeps w post (accept w (greedy w pre) i)
  have hpre := (accept_keeps w (greedy w pre) i).trans hstep
  refine ⟨hpre, fun he' => hi (hpre he'), lt_of_not_ge ?_⟩
  intro hnew
  apply hi
  apply hstep
  simp [accept, hnew]

private def precedes {d n : ℕ} (center : Fin n → Signal d) (y : Signal d) (i j : Fin n) : Prop :=
  dist y (center i) < dist y (center j) ∨ (dist y (center i) = dist y (center j) ∧ i ≤ j)

private theorem precedes_trans {d n : ℕ} (center : Fin n → Signal d) (y : Signal d) (i j k : Fin n)
    (h₁ : precedes center y i j) (h₂ : precedes center y j k) : precedes center y i k := by
  rcases h₁ with h | ⟨h, hij⟩ <;> rcases h₂ with h' | ⟨h', hjk⟩
  · exact Or.inl (h.trans h')
  · exact Or.inl (h.trans_le h'.le)
  · exact Or.inl (h.le.trans_lt h')
  · exact Or.inr ⟨h.trans h', hij.trans hjk⟩

private theorem precedes_total {d n : ℕ} (center : Fin n → Signal d) (y : Signal d) (i j : Fin n) :
    precedes center y i j ∨ precedes center y j i := by
  rcases lt_trichotomy (dist y (center i)) (dist y (center j)) with h | h | h
  · exact Or.inl (Or.inl h)
  · exact (le_total i j).elim (fun hij => Or.inl (Or.inr ⟨h, hij⟩)) (fun hji => Or.inr (Or.inr ⟨h.symm, hji⟩))
  · exact Or.inr (Or.inl h)

private noncomputable def profile {d n : ℕ} (center : Fin n → Signal d) (r : ℝ) (y : Signal d) :
    (Fin n → Bool) × (Fin n → Fin n → Bool) := by
  classical
  exact (fun i => decide (dist y (center i) < r), fun i j => decide (precedes center y i j))

private def candidateList {n : ℕ} (p : (Fin n → Bool) × (Fin n → Fin n → Bool)) : List (Fin n) :=
  ((List.ofFn id).filter p.1).mergeSort p.2

/-- The candidate ball is open. Distance ties are broken by label index. -/
noncomputable def nearestCandidates {d n : ℕ} (center : Fin n → Signal d) (r : ℝ) (y : Signal d) : List (Fin n) :=
  candidateList (profile center r y)

theorem nearestCandidates_mem {d n : ℕ} (center : Fin n → Signal d) (r : ℝ) (y : Signal d) (i : Fin n) :
    i ∈ nearestCandidates center r y ↔ dist y (center i) < r := by
  classical
  simp only [nearestCandidates, candidateList, List.mem_mergeSort, List.mem_filter, profile, decide_eq_true_eq]
  exact ⟨And.right, fun h => ⟨List.mem_ofFn.mpr ⟨i, rfl⟩, h⟩⟩

theorem nearestCandidates_ordered {d n : ℕ} (center : Fin n → Signal d) (r : ℝ) (y : Signal d) :
    (nearestCandidates center r y).Pairwise (fun i j =>
      dist y (center i) < dist y (center j) ∨ (dist y (center i) = dist y (center j) ∧ i ≤ j)) := by
  classical
  have ht (i j k : Fin n) : (profile center r y).2 i j → (profile center r y).2 j k →
      (profile center r y).2 i k := by
    simpa only [profile, decide_eq_true_eq] using precedes_trans center y i j k
  have hl (i j : Fin n) : (profile center r y).2 i j || (profile center r y).2 j i := by
    simpa only [profile, Bool.or_eq_true, decide_eq_true_eq] using precedes_total center y i j
  have hs := List.pairwise_mergeSort ht hl ((List.ofFn id).filter (profile center r y).1)
  change (nearestCandidates center r y).Pairwise (fun i j => ((profile center r y).2 i j : Prop)) at hs
  refine hs.imp (fun {i j} h => ?_)
  change precedes center y i j
  exact of_decide_eq_true (show decide (precedes center y i j) = true from h)

private theorem profile_measurable {d n : ℕ} (center : Fin n → Signal d) (r : ℝ) :
    Measurable (profile center r) := by
  classical
  have hd (i : Fin n) : Measurable (fun y : Signal d => dist y (center i)) :=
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

theorem nearestCandidates_measurable {d n : ℕ} (center : Fin n → Signal d) (r : ℝ) (l : List (Fin n)) :
    MeasurableSet {y | nearestCandidates center r y = l} :=
  profile_measurable center r (Set.to_countable {p | candidateList p = l}).measurableSet

noncomputable def nearestOffers {d n : ℕ} (w : Weights n) (center : Fin n → Signal d) (r : ℝ)
    (y : Signal d) : Finset (Fin n) := greedy w (nearestCandidates center r y)

theorem nearestOffers_measurable {d n : ℕ} (w : Weights n) (center : Fin n → Signal d) (r : ℝ) :
    Measurable (nearestOffers w center r) :=
  (measurable_of_countable (fun p => greedy w (candidateList p))).comp (profile_measurable center r)

theorem nearestOffers_capacity {d n : ℕ} (w : Weights n) (center : Fin n → Signal d) (r : ℝ) (y : Signal d) :
    load w (nearestOffers w center r y) ≤ 1 := greedy_capacity w _

theorem nearestOffers_inside {d n : ℕ} (w : Weights n) (center : Fin n → Signal d) (r : ℝ)
    {y : Signal d} {i : Fin n} (hi : i ∈ nearestOffers w center r y) : dist y (center i) < r :=
  (nearestCandidates_mem center r y i).mp (greedy_mem_candidates w hi)

/-- Every missed candidate has an overweight witness of earlier accepted
labels, all at no greater distance, together with the missed label itself. -/
theorem nearestOffers_missed {d n : ℕ} (w : Weights n) (center : Fin n → Signal d) (r : ℝ)
    {y : Signal d} {i : Fin n} (hi : i ∉ nearestOffers w center r y) :
    r ≤ dist y (center i) ∨ ∃ s : Finset (Fin n), s ⊆ nearestOffers w center r y ∧ i ∉ s ∧
      1 < load w (insert i s) ∧ ∀ j ∈ s, dist y (center j) ≤ dist y (center i) := by
  by_cases hr : dist y (center i) < r
  · right
    obtain ⟨pre, post, hl⟩ := List.append_of_mem ((nearestCandidates_mem center r y i).mpr hr)
    have hm : i ∉ greedy w (pre ++ i :: post) := by rw [← hl]; exact hi
    obtain ⟨hs, hne, hweight⟩ := greedy_rejected w hm
    refine ⟨greedy w pre, ?_, hne, hweight, ?_⟩
    · simpa only [nearestOffers, hl] using hs
    · intro j hj
      have horder := nearestCandidates_ordered center r y
      rw [hl, List.pairwise_append] at horder
      exact (horder.2.2 j (greedy_mem_candidates w hj) i (List.mem_cons_self ..)).elim le_of_lt
        (fun h => h.1.le)
  · exact Or.inl (le_of_not_gt hr)

/-- Packing constraint on every open ball, including centers outside the code. -/
def OpenBallPacking {d n : ℕ} (w : Weights n) (center : Fin n → Signal d) (r : ℝ) : Prop :=
  ∀ y : Signal d, ∀ s : Finset (Fin n), (∀ i ∈ s, dist y (center i) < r) → load w s ≤ 1

/-- Under the leading unit-ball packing constraint, a rejected candidate and
its earlier offers force a noise displacement at least the common dilation. -/
theorem missed_dilation_distance {d n : ℕ} (w : Weights n) (leading : Fin n → Signal d)
    (hp : OpenBallPacking w leading 1) {a : ℝ} (ha : 0 < a) (r : ℝ) {y : Signal d} {i : Fin n}
    (hi : i ∉ nearestOffers w (fun j => a • leading j) r y) :
    r ≤ dist y (a • leading i) ∨ a ≤ dist y (a • leading i) := by
  rcases nearestOffers_missed w (fun j => a • leading j) r hi with ho | ⟨s, _, _, hw, hd⟩
  · exact Or.inl ho
  · right
    by_contra! hsmall
    apply (not_le_of_gt hw)
    apply hp (a⁻¹ • y) (insert i s)
    intro j hj
    have ht : dist y (a • leading j) < a := by
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact hsmall
      · exact (hd j hj).trans_lt hsmall
    calc
      dist (a⁻¹ • y) (leading j) = dist (a⁻¹ • y) (a⁻¹ • (a • leading j)) := by
        rw [smul_smul, inv_mul_cancel₀ ha.ne', one_smul]
      _ = dist y (a • leading j) / a := by
        rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (inv_nonneg.mpr ha.le), div_eq_inv_mul]
      _ < 1 := (div_lt_iff₀ ha).mpr (by simpa using ht)

#print axioms nearestOffers_measurable
#print axioms nearestOffers_missed
#print axioms missed_dilation_distance

end Journal.Fractional
