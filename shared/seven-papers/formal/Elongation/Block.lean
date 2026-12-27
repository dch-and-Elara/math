import Blocks.Damage
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators

namespace Seven.Elongation
open Journal.Blocks

theorem sumFin_eq {m : ℕ} (f : Fin m → ℕ) : sumFin f = ∑ i, f i := by
  simp [sumFin, List.sum_ofFn]

variable {n : ℕ}

/-- If the two chosen slots agree we put a triangle in that colour.
If they differ, the two paths use these slots and all remaining slots are stars. -/
def paint (r s : Fin (n+1)) : Label (n+1) → Fin (n+1)
  | ⟨.e12,_⟩ => r
  | ⟨.e13,_⟩ => s
  | ⟨.e23,_⟩ => r
  | ⟨.e34,j⟩ => s.succAbove j
  | ⟨.e24,j⟩ => r.succAbove j
  | ⟨.e14,j⟩ => r.succAbove j

theorem spoke (c r : Fin (n+1)) :
    sumFin (fun j : Fin n => indicator c (r.succAbove j)) = if c = r then 0 else 1 := by
  rw [sumFin_eq]
  have h := Fin.sum_univ_succAbove (indicator c) r
  have e : ∑ i, indicator c i = 1 := by simp [indicator]
  rw [e] at h
  by_cases hc : c = r
  · rw [ite_eq_left hc]
    rw [show indicator c r = 1 by simp [indicator,hc]] at h
    omega
  · rw [ite_eq_right hc]
    rw [show indicator c r = 0 by simp [indicator,hc]] at h
    omega

def six (l m : Bool) : Counts
  | .e12 => if l then 1 else 0
  | .e13 => if m then 1 else 0
  | .e23 => if l then 1 else 0
  | .e34 => if m then 0 else 1
  | .e24 => if l then 0 else 1
  | .e14 => if l then 0 else 1

theorem shape (r s c : Fin (n+1)) :
    colourCounts (paint r s) c = six (decide (c=r)) (decide (c=s)) := by
  funext e
  cases e
  · change sumFin (fun _ : Fin 1 => indicator c r) = _
    simp [sumFin_const,indicator,six]
  · change sumFin (fun _ : Fin 1 => indicator c s) = _
    simp [sumFin_const,indicator,six]
  · change sumFin (fun _ : Fin 1 => indicator c r) = _
    simp [sumFin_const,indicator,six]
  · change sumFin (fun j : Fin n => indicator c (s.succAbove j)) = _
    simpa [six] using spoke c s
  · change sumFin (fun j : Fin n => indicator c (r.succAbove j)) = _
    simpa [six] using spoke c r
  · change sumFin (fun j : Fin n => indicator c (r.succAbove j)) = _
    simpa [six] using spoke c r

theorem local_costs (l m : Bool) :
    gNullity (six l m) = (if l && m then 1 else 0) ∧
    hNullity (six l m) = (if l ^^ m then 1 else 0) := by
  cases l <;> cases m <;> decide

theorem typeI (r c : Fin (n+1)) :
    gNullity (colourCounts (paint r r) c) = indicator c r ∧
    hNullity (colourCounts (paint r r) c) = 0 := by
  rw [shape,(local_costs _ _).1,(local_costs _ _).2]
  by_cases h : c=r <;> simp [indicator,h]

theorem typeII (r s c : Fin (n+1)) (hrs : r ≠ s) :
    gNullity (colourCounts (paint r s) c) = 0 ∧
    hNullity (colourCounts (paint r s) c) = indicator c r + indicator c s := by
  rw [shape,(local_costs _ _).1,(local_costs _ _).2]
  by_cases h : c=r
  · subst c; simp [indicator,hrs]
  by_cases h' : c=s <;> simp [indicator,h,h',Ne.symm hrs]

#print axioms typeI
#print axioms typeII
end Seven.Elongation
