import Elongation.Stars
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Sum

open scoped Classical
namespace Seven.Elongation
noncomputable section
variable {E : Type} [Fintype E] {l d : ℕ}

theorem mass_card (s : E → Prop) : mass s = Fintype.card {z // s z} := by
  rw [mass, Fintype.card_subtype, Finset.card_filter]

lemma head_size (hd : d ≤ l) : (∑ i : Fin l, if i.val < d then 1 else 0 : ℕ) = d := by
  rw [← Finset.card_filter, Fin.card_filter_val_lt, min_eq_right hd]

lemma mass_split (s q : E → Prop) :
    mass q = (∑ z : {z // s z}, if q z then 1 else 0) +
        (∑ z : {z // ¬ s z}, if q z then 1 else 0) := by
  unfold mass
  rw [← (Equiv.sumCompl s).sum_comp (fun z => if q z then (1:ℕ) else 0),
    Fintype.sum_sum_type]
  rfl

theorem cycle_extend (s : E → Prop) (hl : 0 < l) (he : Fintype.card E - mass s = l)
    (hd : d ≤ l) : ∃ p : Fin l → E → Prop,
      (∀ j z, s z → p j z) ∧ (∀ j, mass (p j) = mass s + d) ∧
      ∀ z, (∑ j, if p j z then 1 else 0 : ℕ) = if s z then l else d := by
  let _ : NeZero l := ⟨hl.ne'⟩
  let e : {z // ¬ s z} ≃ Fin l := Fintype.equivFinOfCardEq (by
    rw [Fintype.card_subtype_compl, ← mass_card, he])
  let p (j : Fin l) (z : E) : Prop := if h : s z then True else (e ⟨z,h⟩ + j).val < d
  refine ⟨p,fun j z h => by simp [p,h], ?_, ?_⟩
  · intro j
    have hj := (e.trans (Equiv.addRight j)).sum_comp
      (fun i : Fin l => if i.val < d then (1:ℕ) else 0)
    rw [head_size hd] at hj
    rw [mass_split s, mass_card s]
    congr 1
    · rw [Fintype.card_eq_sum_ones]
      exact Finset.sum_congr rfl fun z _ => by simp [p,z.property]
    · refine Eq.trans (Finset.sum_congr rfl ?_) hj
      intro z _
      simp [p,z.property]
      congr 1
  · intro z
    by_cases h : s z
    · simp [p,h]
    · have hz := Equiv.sum_comp (Equiv.addLeft (e ⟨z,h⟩))
        (fun i : Fin l => if i.val < d then (1:ℕ) else 0)
      rw [head_size hd] at hz
      rw [ite_eq_right h]
      refine Eq.trans (Finset.sum_congr rfl ?_) hz
      intro i _
      simp [p,h]
      congr 1
end
end Seven.Elongation
