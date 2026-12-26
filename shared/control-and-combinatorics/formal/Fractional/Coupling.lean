import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Card

namespace Journal.Fractional

open scoped BigOperators

abbrev Outcome (n : ℕ) := Option (Fin n)

structure Weights (n : ℕ) where
  mass : Fin n → ℝ
  nonneg : ∀ i, 0 ≤ mass i
  le_one : ∀ i, mass i ≤ 1

def load {n : ℕ} (w : Weights n) (s : Finset (Fin n)) : ℝ := ∑ i ∈ s, w.mass i

theorem load_mono {n : ℕ} (w : Weights n) {s t : Finset (Fin n)} (h : s ⊆ t) :
    load w s ≤ load w t := Finset.sum_le_sum_of_subset_of_nonneg h (fun i _ _ => w.nonneg i)

def receiverMass {n : ℕ} (w : Weights n) (s : Finset (Fin n)) : Outcome n → ℝ
  | none => 1 - load w s
  | some i => if i ∈ s then w.mass i else 0

@[simp] theorem receiverMass_none {n : ℕ} (w : Weights n) (s : Finset (Fin n)) :
    receiverMass w s none = 1 - load w s := rfl

@[simp] theorem receiverMass_some {n : ℕ} (w : Weights n) (s : Finset (Fin n)) (i : Fin n) :
    receiverMass w s (some i) = if i ∈ s then w.mass i else 0 := rfl

theorem receiverMass_nonneg {n : ℕ} (w : Weights n) {s : Finset (Fin n)} (hs : load w s ≤ 1)
    (v : Outcome n) : 0 ≤ receiverMass w s v := by
  cases v with
  | none => exact sub_nonneg.mpr hs
  | some i => rw [receiverMass_some]; split_ifs; exact w.nonneg i; exact le_rfl

theorem receiverMass_total {n : ℕ} (w : Weights n) (s : Finset (Fin n)) :
    ∑ v : Outcome n, receiverMass w s v = 1 := by
  rw [Fintype.sum_option, receiverMass_none]
  simp_rw [receiverMass_some]
  rw [← Finset.sum_filter]
  have he : Finset.univ.filter (· ∈ s) = s := by ext i; simp
  rw [he]
  exact sub_add_cancel _ _

def activeSet {n : ℕ} : Outcome n → Finset (Fin n)
  | none => ∅
  | some i => {i}

def senderMass {n : ℕ} (w : Weights n) (m : Outcome n) : Outcome n → ℝ :=
  receiverMass w (activeSet m)

theorem senderMass_nonneg {n : ℕ} (w : Weights n) (m u : Outcome n) : 0 ≤ senderMass w m u := by
  apply receiverMass_nonneg
  cases m with
  | none => simp [activeSet, load]
  | some i => simpa [activeSet, load] using w.le_one i

theorem senderMass_total {n : ℕ} (w : Weights n) (m : Outcome n) :
    ∑ u : Outcome n, senderMass w m u = 1 := receiverMass_total w (activeSet m)

@[simp] theorem senderMass_active {n : ℕ} (w : Weights n) (i : Fin n) :
    senderMass w (some i) (some i) = w.mass i := by simp [senderMass, activeSet]

@[simp] theorem senderMass_default {n : ℕ} (w : Weights n) (i : Fin n) :
    senderMass w (some i) none = 1 - w.mass i := by simp [senderMass, activeSet, load]

@[simp] theorem senderMass_no_trigger {n : ℕ} (w : Weights n) (u : Outcome n) :
    senderMass w none u = if u = none then 1 else 0 := by cases u <;> simp [senderMass, activeSet, load]

theorem senderMass_only_trigger {n : ℕ} (w : Weights n) {i j : Fin n} (h : j ≠ i) :
    senderMass w (some i) (some j) = 0 := by simp [senderMass, activeSet, h]

private def matchedSender {n : ℕ} (i : Fin n) (v : Outcome n) : Outcome n :=
  if v = some i then some i else none

private def matched {n : ℕ} (w : Weights n) (s : Finset (Fin n)) (i : Fin n) (u v : Outcome n) : ℝ :=
  if u = matchedSender i v then receiverMass w s v else 0

/-- Couple the entire mass of an offered active label to the identical receiver
label. Every other receiver outcome belongs to the default sender branch in
that case. Without a matched offer, use the product of the two marginals. -/
def coupling {n : ℕ} (w : Weights n) (s : Finset (Fin n)) (m u v : Outcome n) : ℝ :=
  match m with
  | none => senderMass w none u * receiverMass w s v
  | some i => if i ∈ s then matched w s i u v else senderMass w (some i) u * receiverMass w s v

theorem coupling_nonneg {n : ℕ} (w : Weights n) {s : Finset (Fin n)} (hs : load w s ≤ 1)
    (m u v : Outcome n) : 0 ≤ coupling w s m u v := by
  cases m with
  | none => exact mul_nonneg (senderMass_nonneg w none u) (receiverMass_nonneg w hs v)
  | some i =>
    change 0 ≤ if i ∈ s then matched w s i u v else senderMass w (some i) u * receiverMass w s v
    split_ifs
    · unfold matched
      split_ifs
      · exact receiverMass_nonneg w hs v
      · exact le_rfl
    · exact mul_nonneg (senderMass_nonneg w (some i) u) (receiverMass_nonneg w hs v)

private theorem matched_column {n : ℕ} (w : Weights n) (s : Finset (Fin n)) (i : Fin n) (v : Outcome n) :
    ∑ u : Outcome n, matched w s i u v = receiverMass w s v := by
  classical
  simp [matched]

private theorem matched_row {n : ℕ} (w : Weights n) {s : Finset (Fin n)} {i : Fin n} (hi : i ∈ s)
    (u : Outcome n) : ∑ v : Outcome n, matched w s i u v = senderMass w (some i) u := by
  classical
  cases u with
  | none =>
    have he (v : Outcome n) : matched w s i none v =
        receiverMass w s v - (if v = some i then receiverMass w s (some i) else 0) := by
      by_cases hv : v = some i <;> simp [matched, matchedSender, hv]
    simp_rw [he, Finset.sum_sub_distrib, receiverMass_total, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true, senderMass_default, receiverMass_some, ite_eq_left hi]
  | some j =>
    have he (v : Outcome n) : matched w s i (some j) v =
        if v = some i then (if j = i then w.mass i else 0) else 0 := by
      by_cases hv : v = some i <;> simp [matched, matchedSender, hv, hi]
    simp_rw [he]
    by_cases hj : j = i <;> simp [senderMass, activeSet, hj]

theorem coupling_sender {n : ℕ} (w : Weights n) (s : Finset (Fin n)) (m u : Outcome n) :
    ∑ v : Outcome n, coupling w s m u v = senderMass w m u := by
  cases m with
  | none => simp only [coupling, ← Finset.mul_sum, receiverMass_total, mul_one]
  | some i =>
    by_cases hi : i ∈ s
    · simp only [coupling, ite_eq_left hi, matched_row w hi]
    · simp only [coupling, ite_eq_right hi, ← Finset.mul_sum, receiverMass_total, mul_one]

theorem coupling_receiver {n : ℕ} (w : Weights n) (s : Finset (Fin n)) (m v : Outcome n) :
    ∑ u : Outcome n, coupling w s m u v = receiverMass w s v := by
  cases m with
  | none => simp only [coupling, ← Finset.sum_mul, senderMass_total, one_mul]
  | some i =>
    by_cases hi : i ∈ s
    · simp only [coupling, ite_eq_left hi, matched_column]
    · simp only [coupling, ite_eq_right hi, ← Finset.sum_mul, senderMass_total, one_mul]

theorem coupling_total {n : ℕ} (w : Weights n) (s : Finset (Fin n)) (m : Outcome n) :
    ∑ u : Outcome n, ∑ v : Outcome n, coupling w s m u v = 1 := by
  simp only [coupling_sender, senderMass_total]

theorem coupling_matched {n : ℕ} (w : Weights n) {s : Finset (Fin n)} {i : Fin n} (hi : i ∈ s)
    (v : Outcome n) : coupling w s (some i) (some i) v = if v = some i then w.mass i else 0 := by
  by_cases hv : v = some i <;> simp [coupling, matched, matchedSender, hi, hv]

theorem coupling_independent {n : ℕ} (w : Weights n) {s : Finset (Fin n)} {i : Fin n} (hi : i ∉ s)
    (u v : Outcome n) : coupling w s (some i) u v = senderMass w (some i) u * receiverMass w s v := by
  simp [coupling, hi]

#print axioms coupling_nonneg
#print axioms coupling_sender
#print axioms coupling_receiver
#print axioms coupling_matched
#print axioms coupling_independent

end Journal.Fractional
