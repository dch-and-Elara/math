import Tower.NormFamily
import Tower.NormInitial

namespace Seven.Tower.Norm
open Primes Finset Seven.Tower.Order
noncomputable section

theorem signs_of_good (D : Data) (h : ∀ p, D.good p → Signs p) (m : ℕ) :
    ∀ k, 2 ≤ k → k < 2*m → Signs (D.seq k) :=
  fun k _ _ => h _ (D.ok k).1

namespace Inputs
variable {D : Data} {X : ℕ → ℚ → Type} [∀ n d, AddCommGroup (X n d)]
  {m : ℕ} (H : Inputs D X m)
include H

theorem initial_orders (avoid : ¬ D.good 85121) :
    Nat.card (X 1 1) = 2^6 ∧ Nat.card (X 1 (-1617299)) = 2^10 ∧
      Nat.card (X 2 1) = 2^18 := by
  let T := H.steps avoid
  have e0 : T.first ∅ false = 2^6 := by rw [T.stepA ∅ (empty_subset _)]; decide
  have e1 : T.first ∅ true = 2^10 := by rw [T.stepA ∅ (empty_subset _)]; decide
  have e2 : T.layer 0 ∅ = 2^18 := by rw [T.stepB ∅ (empty_subset _),e0,e1]; decide
  change Nat.card (X 1 (firstTwist D ∅ false)) = _ at e0
  change Nat.card (X 1 (firstTwist D ∅ true)) = _ at e1
  change Nat.card (X 2 (packet D ∅)) = _ at e2
  norm_num [firstTwist,packet,Data.radicand] at e0 e1 e2 ⊢
  exact ⟨e0,e1,e2⟩

theorem all_orders (avoid : ¬ D.good 85121) (j : ℕ) (hj : j ≤ m)
    (s : Finset ℕ) (hs : s ⊆ range m) (ha : ∀ i ∈ s, j ≤ i) :
    Nat.card (X (j+2) (packet D s)) =
      2^((∑ t ∈ (range j).powerset, packets (s ∪ t)) + correction (j+2)) :=
  (H.steps avoid).layer_card j hj s hs ha

theorem first_pair (avoid : ¬ D.good 85121) (hm : 0 < m) :
    Nat.card (X 3 1) = 2^44 := by
  have h := H.all_orders avoid 1 hm ∅ (empty_subset _) (by simp)
  simp only [empty_union,order_formula,packet,prod_empty] at h
  exact h

theorem top (avoid : ¬ D.good 85121) :
    Finite (X (m+2) 1) ∧ Nat.card (X (m+2) 1) = 2^((8*(m+2)-6)*2^m+8) := by
  refine ⟨?_,H.final_card avoid⟩
  simpa [packet] using H.layer_finite m le_rfl ∅ (empty_subset _) (by simp)

end Inputs

namespace Family
variable {D : Data} {X Y : ℕ → ℚ → Type} [∀ n d, AddCommGroup (X n d)]
  [∀ n d, AddCommGroup (Y n d)] {m : ℕ} (H : Family D X Y m)
include H

def steps (H : Family D X Y m) (avoid : ¬ D.good 85121) (h : ∀ p, D.good p → Signs p) :
    Order.NormSteps m :=
  (H.inputs avoid (signs_of_good D h m)).steps avoid

theorem top_bridge (avoid : ¬ D.good 85121) (h : ∀ p, D.good p → Signs p)
    [Fintype (X (m+2) 1)] :
    Fintype.card (X (m+2) 1) = (H.steps avoid h).layer m ∅ :=
  (H.inputs avoid (signs_of_good D h m)).top_bridge avoid

theorem top (avoid : ¬ D.good 85121) (h : ∀ p, D.good p → Signs p) :
    Finite (Y (m+2) 1) ∧ Finite (X (m+2) 1) ∧
      Nat.card (X (m+2) 1) = 2^((8*(m+2)-6)*2^m+8) := by
  refine ⟨?_,(H.inputs avoid (signs_of_good D h m)).top avoid⟩
  simpa [packet] using H.layer_finite avoid m le_rfl ∅ (empty_subset _) (by simp)

theorem restrict {r : ℕ} (hr : r ≤ m) : Family D X Y r where
  rational s hs := H.rational s (Subset.trans hs (range_mono hr))
  a s hs := H.a s (Subset.trans hs (range_mono hr))
  b s hs := H.b s (Subset.trans hs (range_mono hr))
  pair j hj s hs := H.pair j (lt_of_lt_of_le hj hr) s (Subset.trans hs (range_mono hr))

theorem initial_orders (avoid : ¬ D.good 85121) :
    Nat.card (X 1 1) = 2^6 ∧ Nat.card (X 1 (-1617299)) = 2^10 ∧
      Nat.card (X 2 1) = 2^18 :=
  ((H.restrict (Nat.zero_le m)).inputs avoid (fun k hk h' => by omega)).initial_orders avoid

theorem first_pair (avoid : ¬ D.good 85121) (hm : 0 < m) :
    Nat.card (X 3 1) = 2^44 :=
  ((H.restrict (show 1 ≤ m from hm)).inputs avoid
    (fun k hk h' => by omega)).first_pair avoid (by decide)

end Family
end
#print axioms Family.initial_orders
#print axioms Family.first_pair
#print axioms Family.steps
#print axioms Family.top_bridge
#print axioms Family.top
#print axioms signs_of_good
#print axioms Inputs.initial_orders
#print axioms Inputs.first_pair
#print axioms Inputs.all_orders
#print axioms Inputs.top
end Seven.Tower.Norm
