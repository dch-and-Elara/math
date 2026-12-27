import Tower.Main

namespace Seven.Tower.Order
open Finset

/-- Aggregate of the two new ramified primes. Above either prime the
residue degree can separately be 1 or 2. -/
def ramified (j f : ℕ) := (2^(j+2) / f)*f

lemma ramified_eq (j f : ℕ) (hf : f = 1 ∨ f = 2) : ramified j f = 2^(j+2) := by
  rcases hf with rfl | rfl
  · simp [ramified]
  · exact Nat.div_mul_cancel (by rw [pow_succ]; exact dvd_mul_left _ _)

def rational (s : Finset ℕ) (a b : Bool) : ℕ :=
  if s = ∅ then if a || b then 4 else 0
  else if a || b then 2*s.card+2 else 2*s.card

/-- Cardinalities, not logarithms. The inputs concern one extension
at a time, including the two initial directions. -/
structure NormSteps (m : ℕ) where
  first : Finset ℕ → Bool → ℕ
  layer : ℕ → Finset ℕ → ℕ
  f : ℕ → ℕ
  g : ℕ → ℕ
  df : ∀ j < m, f j = 1 ∨ f j = 2
  dg : ∀ j < m, g j = 1 ∨ g j = 2
  stepA : ∀ s ⊆ range m, ∀ b, first s b =
    2^(rational s false b) * 2^(rational s true b) * 2^(4-2 : ℕ)
  stepB : ∀ s ⊆ range m, layer 0 s = first s false * first s true * 2^(4-2 : ℕ)
  higher : ∀ j < m, ∀ s ⊆ range m, (∀ i ∈ s, j < i) →
    layer (j+1) s = layer j s * layer j (insert j s) *
      2 ^ (ramified j (f j) + ramified j (g j) - 2)

variable {m : ℕ} (D : NormSteps m)

lemma NormSteps.layer_card (j : ℕ) (hj : j ≤ m) (s : Finset ℕ) (hs : s ⊆ range m)
    (ha : ∀ i ∈ s, j ≤ i) :
    D.layer j s = 2^((∑ t ∈ (range j).powerset, packets (s ∪ t)) + correction (j+2)) := by
  induction j generalizing s with
  | zero =>
    rw [D.stepB s hs,D.stepA s hs,D.stepA s hs,show correction (0+2) = 6 by decide]
    simp only [range_zero,powerset_empty,sum_singleton,union_empty,← pow_add]
    congr 1
    by_cases e : s = ∅ <;> simp [rational,packets,e]; omega
  | succ j ih =>
    have hi : insert j s ⊆ range m := insert_subset (mem_range.mpr hj) hs
    rw [D.higher j hj s hs ha, ramified_eq _ _ (D.df j hj), ramified_eq _ _ (D.dg j hj),
      ih (by omega) s hs (fun i h => Nat.le_of_succ_le (ha i h)),
      ih (by omega) _ hi (by
        intro i h
        rcases mem_insert.mp h with rfl | h
        · exact le_rfl
        · exact Nat.le_of_succ_le (ha i h)),
      range_add_one, sum_powerset_insert (notMem_range_self (n:=j)),
      step (j+2), ← pow_add, ← pow_add]
    simp only [union_insert,insert_union,δ,show j+2+1 ≠ 1 by omega,ite_false,pow_succ _ (j+2)]
    congr 1
    omega

theorem NormSteps.final_order : D.layer m ∅ = 2^((8*(m+2)-6)*2^m+8) := by
  rw [D.layer_card m le_rfl ∅ (empty_subset _) (by simp)]
  simp only [empty_union,order_formula]

#print axioms NormSteps.final_order
end Seven.Tower.Order
