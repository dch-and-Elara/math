import Common.Small
import Common.ReachCheck

namespace Journal.Forests.Small

open LabelledGraph BigOperators

def threeMasks (i : Fin 3) : Nat := (#[415, 64, 7712] : Array Nat)[i.val]!

def treeMasks (i : Fin 13) : Nat :=
  (#[1815, 1815, 2537, 2796, 2796, 2796, 5465, 5490, 5779, 5779, 6253, 6430, 7586]
    : Array Nat)[i.val]!

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
private theorem three_checked : ∀ i, ReachCheck.forestTest G (bit (threeMasks i)) ∧
    ReachCheck.forestTest H (bit (threeMasks i)) := by decide

def colour (e : Fin 13) : Fin 3 :=
  if bit 415 e then 0 else if bit 64 e then 1 else 2

theorem rows_three : G.Colouring H 3 := by
  have hmem : ∀ (i : Fin 3) (e : Fin 13), colour e = i → bit (threeMasks i) e = true := by
    decide
  refine ⟨colour, fun i => commonForest_mono ?_ (hmem i)⟩
  exact ⟨ReachCheck.forest_of_test _ _ (three_checked i).1,
    ReachCheck.forest_of_test _ _ (three_checked i).2⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem trees_checked : ∀ i, ReachCheck.forestTest G (bit (treeMasks i)) ∧
    ReachCheck.forestTest H (bit (treeMasks i)) := by decide

theorem rows_trees (i : Fin 13) : G.CommonForest H (fun e => bit (treeMasks i) e = true) :=
  ⟨ReachCheck.forest_of_test _ _ (trees_checked i).1,
    ReachCheck.forest_of_test _ _ (trees_checked i).2⟩

theorem rows_tree_multiplicities (e : Fin 13) :
    (∑ i : Fin 13, if bit (treeMasks i) e = true then 1 else 0 : Nat) = 7 := by
  revert e
  decide

theorem rows_fractional : FractionalExact G H (13 / 7 : ℝ) := by
  constructor
  · have hc := feasible_of_uniform _ rows_trees 7 (by decide) (fun e => by
      rw [← rows_tree_multiplicities e]
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : bit (treeMasks i) e = true <;> simp [h])
    simpa only [Fintype.card_fin, Nat.cast_ofNat] using hc
  · rintro c ⟨I, hI, C, rfl⟩
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 7)).mpr
    rw [mul_comm]
    simpa only [Fintype.card_fin, Nat.cast_ofNat] using
      C.card_le_mul_cost 7 (fun i =>
        show (C.labels i).card ≤ 7 from by
          have h := forest_card_lt_vertices (C.labels i) (C.forest i).1 0
          rw [Fintype.card_fin] at h
          omega)

def twoColour (mask : Nat) (e : Fin 13) : Fin 2 := if bit mask e then 0 else 1

private theorem two_of_test (K : LabelledGraph (Fin 8) (Fin 13)) (mask : Nat)
    (h₀ : ReachCheck.forestTest K (bit mask))
    (h₁ : ReachCheck.forestTest K (fun e => !bit mask e)) : K.Colouring K 2 := by
  refine ⟨twoColour mask, fun i => ?_⟩
  have hi : i = 0 ∨ i = 1 := by omega
  rcases hi with rfl | rfl
  · have h := ReachCheck.forest_of_test K _ h₀
    exact ⟨forest_mono h (by intro e he; simpa [twoColour, apply_ite] using he),
      forest_mono h (by intro e he; simpa [twoColour, apply_ite] using he)⟩
  · have h := ReachCheck.forest_of_test K _ h₁
    exact ⟨forest_mono h (by intro e he; simpa [twoColour, apply_ite] using he),
      forest_mono h (by intro e he; simpa [twoColour, apply_ite] using he)⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem rows_individual_upper : G.Colouring G 2 ∧ H.Colouring H 2 :=
  ⟨two_of_test G 95 (by decide) (by decide), two_of_test H 215 (by decide) (by decide)⟩

theorem rows_individual : G.ExactColouring G 2 ∧ H.ExactColouring H 2 := by
  have lower (K : LabelledGraph (Fin 8) (Fin 13)) (c : Nat) (hc : K.Colouring K c) : 2 ≤ c := by
    have h := colouring_card_le (r := 7) hc (fun s hs => by
      have h := forest_card_lt_vertices s hs 0
      rw [Fintype.card_fin] at h
      omega)
    rw [Fintype.card_fin] at h
    omega
  exact ⟨⟨rows_individual_upper.1, lower G⟩, ⟨rows_individual_upper.2, lower H⟩⟩

def hub (z : Option (Fin 8)) : Fin 8 := if z = some 0 then 1 else 0

private theorem twoConnected_of_tests (K : LabelledGraph (Fin 8) (Fin 13))
    (hc : ∀ v : Fin 8, v ∈ ReachCheck.flood K (ReachCheck.deleteSelect K none) (hub none) 8)
    (hd : ∀ z v : Fin 8, v ≠ z →
      v ∈ ReachCheck.flood K (ReachCheck.deleteSelect K (some z)) (hub (some z)) 8) :
    K.TwoConnected := by
  refine ⟨⟨0, 1, 2, by decide⟩, ?_, ?_⟩
  · simpa using ReachCheck.connected_of_test K none (hub none) (fun v _ => hc v)
  · intro z
    simpa using ReachCheck.connected_of_test K (some z) (hub (some z)) (by simpa using hd z)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem rows_twoConnected : G.TwoConnected ∧ H.TwoConnected :=
  ⟨twoConnected_of_tests G (by decide) (by decide), twoConnected_of_tests H (by decide) (by decide)⟩

#print axioms rows_fractional
#print axioms rows_individual
#print axioms rows_twoConnected

end Journal.Forests.Small
