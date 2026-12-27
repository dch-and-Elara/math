import GuardGrowth.Cover
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Fin

namespace Width.GuardGrowth

open scoped BigOperators Classical

def cycleFive (a b : Fin 5) : Prop := b = a + 1 ∨ a = b + 1

def cycleEdge (i : Fin 5) : Finset (Fin 5) := {i,i+1}

def independentPair (i : Fin 5) : Finset (Fin 5) := {i+2,i+4}

private theorem cycleEdge_clique (i : Fin 5) : Clique cycleFive (cycleEdge i) := by
  revert i
  unfold Clique cycleFive cycleEdge
  decide

private theorem pair_independent (i : Fin 5) : Independent cycleFive (independentPair i) := by
  revert i
  unfold Independent cycleFive independentPair
  decide

private theorem contained_in_pair (I : Finset (Fin 5)) (h : Independent cycleFive I) :
    ∃ i : Fin 5, I ⊆ independentPair i := by
  revert I
  unfold Independent cycleFive independentPair
  decide

theorem cycleFive_clique_card {K : Finset (Fin 5)} (hK : Clique cycleFive K) : K.card ≤ 2 := by
  revert K
  unfold Clique cycleFive
  decide

theorem cycleFive_pair_le_alpha (w : Fin 5 → ℝ) (i : Fin 5) :
    w (i+2) + w (i+4) ≤ alpha cycleFive w := by
  have hn : ∀ i : Fin 5, i+2 ≠ i+4 := by decide
  simpa [independentPair, Finset.sum_insert, hn i] using independent_le_alpha w (pair_independent i)

theorem cycleFive_alpha_pair (w : Fin 5 → ℝ) (hw : ∀ i, 0 ≤ w i) :
    ∃ i : Fin 5, alpha cycleFive w = w (i+2) + w (i+4) := by
  obtain ⟨I,hI,he⟩ := exists_alpha cycleFive w
  obtain ⟨i,hi⟩ := contained_in_pair I hI
  refine ⟨i, le_antisymm ?_ (cycleFive_pair_le_alpha w i)⟩
  rw [he]
  have hn : ∀ i : Fin 5, i+2 ≠ i+4 := by decide
  simpa [independentPair, Finset.sum_insert, hn i] using Finset.sum_le_sum_of_subset_of_nonneg hi
    (fun j _ _ => hw j)

private theorem pair_sum (w : Fin 5 → ℝ) :
    (∑ i : Fin 5, (w (i+2) + w (i+4))) = 2 * ∑ i, w i := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.succ_zero_eq_one]
  norm_num
  ring

/-- The five independent pairs give the weighted averaging bound. -/
theorem cycleFive_average_bound (w : Fin 5 → ℝ) :
    (2 / 5 : ℝ) * ∑ i, w i ≤ alpha cycleFive w := by
  have h := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => cycleFive_pair_le_alpha w i)
  rw [pair_sum] at h
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  norm_num at h
  linarith

private noncomputable def edgeWeight (w : Fin 5 → ℝ) (i : Fin 5) : ℝ :=
  (∑ j, w j) / 2 - (w (i+2) + w (i+4))

private theorem edgeWeight_sum (w : Fin 5 → ℝ) :
    (∑ i, edgeWeight w i) = (∑ i, w i) / 2 := by
  simp only [edgeWeight, Finset.sum_sub_distrib, pair_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

private theorem edgeWeight_covers (w : Fin 5 → ℝ) (v : Fin 5) :
    (∑ i, if v ∈ cycleEdge i then edgeWeight w i else 0) = w v := by
  fin_cases v <;>
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, cycleEdge, edgeWeight,
      Fin.succ_zero_eq_one, Finset.mem_insert, Finset.mem_singleton] <;>
    norm_num <;> ring

private theorem cap_pairs_by_enlarging (w : Fin 5 → ℝ) {b : ℝ}
    (hw : ∀ j, 0 ≤ w j) (hpair : ∀ i : Fin 5, w (i+2) + w (i+4) ≤ b)
    (hbal : (∑ j, w j) ≤ 2*b) (i : Fin 5) (hi : b = w (i+2)+w (i+4)) :
    ∃ w' : Fin 5 → ℝ, (∀ j, w j ≤ w' j) ∧ (∑ j, w' j) = 2*b ∧
      ∀ j : Fin 5, w' (j+2) + w' (j+4) ≤ b := by
  let gap := 2*b - ∑ j, w j
  let w' (j : Fin 5) := w j + if j = i+3 then gap else 0
  refine ⟨w', fun j => le_add_of_nonneg_right (by
    split <;> simp [gap, sub_nonneg.mpr hbal]), ?_, ?_⟩
  · simp [w', Finset.sum_add_distrib, gap]
  · intro j
    have h := hpair j
    fin_cases i <;> fin_cases j <;>
      simp only [w', gap, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.succ_zero_eq_one] at * <;>
      norm_num at * <;> linarith [hw 0, hw 1, hw 2, hw 3, hw 4]

private theorem exists_balanced_cover (w : Fin 5 → ℝ) {w' : Fin 5 → ℝ}
    (hle : ∀ j, w j ≤ w' j) (hpair : ∀ i : Fin 5, w' (i+2)+w' (i+4) ≤ (∑ j, w' j)/2) :
    ∃ C : CliqueCover cycleFive w, C.cost = (∑ j, w' j)/2 := by
  have hn (i : Fin 5) : 0 ≤ edgeWeight w' i := sub_nonneg.mpr (hpair i)
  have hc (v : Fin 5) : w v ≤ ∑ i, if v ∈ cycleEdge i then edgeWeight w' i else 0 := by
    rw [edgeWeight_covers]
    exact hle v
  refine ⟨CliqueCover.ofIndexed cycleEdge (edgeWeight w') hn cycleEdge_clique (fun v => ?_), ?_⟩
  · convert hc v using 1
    apply Finset.sum_congr rfl
    intro j _
    by_cases hv : v ∈ cycleEdge j <;> simp [hv]
  · rw [CliqueCover.ofIndexed_cost, edgeWeight_sum]

/-- The exact weighted fractional clique cover value of the five-cycle.
The optimum is given by a nonnegative cover on its five edge cliques. -/
theorem cycleFive_fractional_exact (w : Fin 5 → ℝ) (hw : ∀ i, 0 ≤ w i) :
    (∃ C : CliqueCover cycleFive w, C.cost = max (alpha cycleFive w) ((∑ j, w j) / 2)) ∧
      (∀ D : CliqueCover cycleFive w, max (alpha cycleFive w) ((∑ j, w j) / 2) ≤ D.cost) := by
  constructor
  · by_cases h : alpha cycleFive w ≤ (∑ j,w j)/2
    · rw [max_eq_right h]
      exact exists_balanced_cover w (fun _ => le_rfl) (fun i => (cycleFive_pair_le_alpha w i).trans h)
    · have h' := (lt_of_not_ge h).le
      rw [max_eq_left h']
      obtain ⟨i,hi⟩ := cycleFive_alpha_pair w hw
      obtain ⟨w',hw',hs,hp⟩ := cap_pairs_by_enlarging w hw (cycleFive_pair_le_alpha w)
        (by linarith) i hi
      have hq (i : Fin 5) : w' (i+2)+w' (i+4) ≤ (∑ j, w' j)/2 := by
        rw [hs]
        linarith [hp i]
      obtain ⟨C,he⟩ := exists_balanced_cover w hw' hq
      refine ⟨C, ?_⟩
      rw [he,hs]
      ring
  · intro D
    have hq : ∀ u v, cycleFive u v → u ≠ v := by
      unfold cycleFive
      decide
    apply max_le
    · exact (alpha_le_theta hq w hw).trans (theta_le_cover hq D)
    · have hd := D.sum_le (fun _ => 1) (fun _ => zero_le_one) (b := 2)
        (fun K hK => by simpa using (show (K.card : ℝ) ≤ 2 by
          exact_mod_cast cycleFive_clique_card hK))
      simp only [mul_one] at hd
      linarith

theorem cycleFive_cover_bound (w : Fin 5 → ℝ) (hw : ∀ i, 0 ≤ w i) :
    ∃ C : CliqueCover cycleFive w, C.cost ≤ (5 / 4 : ℝ) * alpha cycleFive w := by
  obtain ⟨⟨C,hC⟩,_⟩ := cycleFive_fractional_exact w hw
  refine ⟨C, ?_⟩
  rw [hC]
  exact max_le (by linarith [alpha_nonneg cycleFive w]) (by linarith [cycleFive_average_bound w])

#print axioms cycleFive_fractional_exact
#print axioms cycleFive_cover_bound

end Width.GuardGrowth
