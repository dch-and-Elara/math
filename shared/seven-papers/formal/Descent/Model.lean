import Descent.Witness
import Tower.Matrices

namespace Seven.Descent

abbrev Coefficients := List ℚ

structure LocalRow where
  place : ℕ
  dimension : ℕ
  witnesses : List Witness
  quotient : List ℕ
  named : List ℕ

structure Run where
  side : Side
  twist : ℤ
  generators : List Coefficients
  labels : List Coefficients
  localRows : List LocalRow
  nullity : ℕ

def places : List ℕ := [0,2,3,11,19,71,79,797,1181,3617,85121]

theorem place_prime {p : ℕ} (h : p ∈ places) : p = 0 ∨ Nat.Prime p := by
  simp only [places, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num

def LocalRow.check (side : Side) (d : ℤ) (g l : ℕ) (r : LocalRow) : Bool :=
  decide (r.place ∈ places ∧ r.witnesses.length = r.dimension ∧
    r.quotient.length = g ∧ r.named.length = l) &&
  (r.witnesses.all (Witness.check side d r.place) &&
    (r.quotient.all (fun n => decide (n < 256)) &&
      r.named.all (fun n => decide (n < 2^r.dimension))))

def Run.check (r : Run) : Bool :=
  r.localRows.all (LocalRow.check r.side r.twist r.generators.length r.labels.length)

/-- Byte packing by source place order, with the first place in the least significant byte. -/
def pack : List ℕ → ℕ
  | [] => 0
  | n :: ns => n + (pack ns <<< 8)

def Run.columns (r : Run) : List ℕ :=
  (List.range r.generators.length).map fun i =>
    pack (r.localRows.map fun row => row.quotient[i]?.getD 0)

theorem check_contains_points {r : Run} (h : r.check = true) {row : LocalRow}
    (hr : row ∈ r.localRows) {w : Witness} (hw : w ∈ row.witnesses) :
    ∃ hp : row.place = 0 ∨ Nat.Prime row.place, Witness.Point r.side r.twist row.place hp w := by
  have hc := List.all_eq_true.mp h row hr
  have hf := of_decide_eq_true (Bool.and_eq_true_iff.mp hc).1
  refine ⟨place_prime hf.1, Witness.check_sound _ _ _ _ _ ?_⟩
  exact List.all_eq_true.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hc).2).1 w hw

theorem check_row_dimension {r : Run} (h : r.check = true) {row : LocalRow}
    (hr : row ∈ r.localRows) :
    row.witnesses.length = row.dimension ∧ row.quotient.length = r.generators.length := by
  have hc := List.all_eq_true.mp h row hr
  have hf := of_decide_eq_true (Bool.and_eq_true_iff.mp hc).1
  exact ⟨hf.2.1,hf.2.2.1⟩

end Seven.Descent
