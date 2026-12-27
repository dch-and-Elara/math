import Common.SmallGraph

namespace Journal.Forests.Small

open LabelledGraph BigOperators

abbrev Round := Fin 13 × (Fin 2 × Bool)

/-- The same tree mask on each old side, and all new labels except one. -/
def liftedMask (r : Round) : Nat :=
  let s := treeMasks r.1
  s + 2^13 * s + 2^26 * (15 - 2^(earNumber r.2).val)

def liftedSet (r : Round) (e : Fin 30) : Prop := bit (liftedMask r) e = true

instance (r : Round) (e : Fin 30) : Decidable (liftedSet r e) := by
  unfold liftedSet
  infer_instance

set_option maxHeartbeats 12000000 in
private theorem lifted_old_bits : ∀ (r : Round) (e : Fin 13),
    bit (liftedMask r) (labelNumber (leftLabel e)) = bit (treeMasks r.1) e ∧
    bit (liftedMask r) (labelNumber (rightLabel e)) = bit (treeMasks r.1) e := by decide

private theorem lifted_new_bits : ∀ (r : Round) (i : Fin 2) (b : Bool),
    bit (liftedMask r) (labelNumber (earLabel i b)) = decide ((i, b) ≠ r.2) := by decide

theorem lifted_forests (r : Round) : finalG.CommonForest finalH (liftedSet r) := by
  rw [← finalG_numbered, ← finalH_numbered]
  have hl (e : Fin 13) : liftedSet r (labelNumber (leftLabel e)) ↔
      bit (treeMasks r.1) e = true := by simp only [liftedSet, (lifted_old_bits r e).1]
  have hr (e : Fin 13) : liftedSet r (labelNumber (rightLabel e)) ↔
      bit (treeMasks r.1) e = true := by simp only [liftedSet, (lifted_old_bits r e).2]
  have he : ∃ i b, ¬ liftedSet r (labelNumber (earLabel i b)) :=
    ⟨r.2.1, r.2.2, by simp [liftedSet, lifted_new_bits]⟩
  refine ⟨(Numbering.forest_iff _ _ _ _).mpr ?_, (Numbering.forest_iff _ _ _ _).mpr ?_⟩
  · exact glue_forest (forest_mono (rows_trees r.1).1 (fun e => (hl e).mp))
      (forest_mono (rows_trees r.1).2 (fun e => (hr e).mp)) he
  · exact glue_forest (forest_mono (rows_trees r.1).2 (fun e => (hl e).mp))
      (forest_mono (rows_trees r.1).1 (fun e => (hr e).mp)) he

/-- Connectivity in the selected subgraph on the full vertex set. -/
def Spanning (K : LabelledGraph (Fin 18) (Fin 30)) (s : Fin 30 → Prop) : Prop :=
  ∀ u v, Reach (K.Adj s) u v

private def spanningTest (K : LabelledGraph (Fin 18) (Fin 30)) (r : Round) : Bool :=
  let seen := ReachCheck.flood K (bit (liftedMask r)) 0 7
  (List.finRange 18).all (fun v => decide (v ∈ seen))

private theorem spanning_of_test (K : LabelledGraph (Fin 18) (Fin 30)) (r : Round)
    (h : spanningTest K r = true) : Spanning K (liftedSet r) := by
  have hv (v : Fin 18) : Reach (K.Adj (liftedSet r)) 0 v := by
    have hm := List.all_eq_true.mp h v (List.mem_finRange v)
    exact ReachCheck.reaches K _ _ _ v (of_decide_eq_true hm)
  exact fun u v => ((hv u).reverse adj_symm).trans (hv v)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 30000000 in
private theorem lifted_spanning_tests : ∀ r : Round,
    spanningTest finalG r = true ∧ spanningTest finalH r = true := by decide

theorem lifted_spanning_trees (r : Round) :
    finalG.CommonForest finalH (liftedSet r) ∧
      Spanning finalG (liftedSet r) ∧ Spanning finalH (liftedSet r) :=
  ⟨lifted_forests r, spanning_of_test _ r (lifted_spanning_tests r).1,
    spanning_of_test _ r (lifted_spanning_tests r).2⟩

theorem lifted_round_count : Fintype.card Round = 52 := by simp [Fintype.card_prod]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 16000000 in
theorem lifted_multiplicity (e : Fin 30) :
    (∑ r : Round, if liftedSet r e then 1 else 0 : Nat) = (if e.val < 26 then 28 else 39) := by
  revert e
  decide

noncomputable def liftedCover : FractionalCover finalG finalH Round where
  labels r := Finset.univ.filter (liftedSet r)
  weight _ := 1 / 28
  nonneg _ := by norm_num
  forest r := commonForest_mono (lifted_forests r) (by simp)
  covers e := by
    let containing := Finset.univ.filter (fun r : Round => liftedSet r e)
    have hcard : containing.card = if e.val < 26 then 28 else 39 := by
      rw [← lifted_multiplicity e, Finset.card_filter]
    have hge : 28 ≤ containing.card := by rw [hcard]; split <;> decide
    calc
      1 ≤ (containing.card : ℝ) / 28 := by
        apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 28)).mpr
        simpa using (show (28 : ℝ) ≤ containing.card by exact_mod_cast hge)
      _ = ∑ r : Round, coverWeight (Finset.univ.filter (liftedSet r)) (1 / 28) e := by
        classical
        calc
          _ = ∑ _ ∈ containing, (1 / 28 : ℝ) := by simp [nsmul_eq_mul, div_eq_mul_inv]
          _ = _ := by
            rw [show containing = Finset.univ.filter (fun r : Round => liftedSet r e) from rfl,
              Finset.sum_filter]
            apply Finset.sum_congr rfl
            intro r _
            by_cases h : liftedSet r e <;> simp [coverWeight, h]

theorem liftedCover_cost : liftedCover.cost = (13 / 7 : ℝ) := by
  change (∑ _ : Round, (1 : ℝ) / 28) = _
  rw [Finset.sum_const, Finset.card_univ, lifted_round_count]
  norm_num [nsmul_eq_mul]

theorem liftedCover_optimal (c : ℝ) (h : FractionalFeasible finalG finalH c) :
    liftedCover.cost ≤ c := by rw [liftedCover_cost]; exact final_fractional.2 c h

#print axioms lifted_spanning_trees
#print axioms lifted_multiplicity
#print axioms liftedCover_optimal

end Journal.Forests.Small
