import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace Seven.Tower.Order
open Finset

/-- Sum of the four rational log-orders for a subset of prime pairs. -/
def packets (s : Finset ℕ) : ℕ :=
  if s = ∅ then 12 else 2*s.card + 3*(2*s.card+2)

lemma all_packets (s : Finset ℕ) :
    ∑ t ∈ s.powerset, packets t = (4*s.card+6)*2^s.card + 6 := by
  have linear (s : Finset ℕ) :
      ∑ t ∈ s.powerset, (8*t.card+6) = (4*s.card+6)*2^s.card := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert x s hx ih =>
      rw [sum_powerset_insert hx,ih,card_insert_of_notMem hx]
      have e : ∑ t ∈ s.powerset, (8*(insert x t).card+6) =
          ∑ t ∈ s.powerset, (8*t.card+6+8) := by
        refine sum_congr rfl fun t ht => ?_
        rw [card_insert_of_notMem (fun h => hx (mem_powerset.mp ht h))]
        ring
      rw [e,sum_add_distrib,ih,sum_const,card_powerset,show (2 ^ s.card) • (8:ℕ) = 2 ^ s.card * 8 by simp,pow_succ]
      ring
  have eq (t : Finset ℕ) : packets t = 8*t.card+6+(if t=∅ then 6 else 0) := by
    by_cases ht : t=∅ <;> simp [packets,ht]; ring
  simp only [eq,sum_add_distrib (f := fun t : Finset ℕ => 8*t.card+6)]
  rw [linear]
  simp

def δ (i : ℕ) := if i = 1 then 4 else 2^i

def correction (n : ℕ) : ℕ :=
  ∑ j ∈ range n, 2^(n-1-j) * (δ (j+1)-2)

lemma step (n : ℕ) : correction (n+1) = 2*correction n + (δ (n+1)-2) := by
  unfold correction
  rw [sum_range_succ,mul_sum]
  congr 1
  · refine sum_congr rfl fun j hj => ?_
    rw [show n+1-1-j = n-1-j+1 by have := mem_range.mp hj; omega,pow_succ']
    ring
  · simp

lemma correction_eq (m : ℕ) :
    correction (m+2) = (m+1)*2^(m+2)+2 := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [show m.succ+2=m+2+1 by omega,step,ih,δ,ite_eq_right (by omega)]
    have ho : 2 ≤ (2:ℕ)^(m+2+1) := by
      rw [pow_succ]
      have h : 0 < (2:ℕ)^(m+2) := Nat.pow_pos (by decide)
      omega
    rw [pow_succ _ (m+2)] at ho ⊢
    have e := Nat.sub_add_cancel ho
    nlinarith

theorem order_formula (m : ℕ) :
    (∑ s ∈ (range m).powerset, packets s) + correction (m+2) =
      (8*(m+2)-6)*2^m + 8 := by
  rw [all_packets,card_range,correction_eq,show 8*(m+2)-6=8*m+10 by omega,pow_add]
  ring

#print axioms order_formula
end Seven.Tower.Order
