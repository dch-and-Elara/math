import Article.Minimum

namespace Multislice
open Finset
open scoped Classical
noncomputable section
variable {I B P G : Type} [Fintype I] [Fintype B] [Fintype P] [AddCommGroup G]
    {μ : P → ℕ} {ν : B → ℕ}

def FitsContent (ν : B → ℕ) (μ : P → ℕ) :=
  ∀ T : Finset B, ∑ b ∈ T, ν b ≤ budget μ T.card

omit [Fintype I] [Fintype B] in
theorem total_uses (R : Finset I) (x : Word I B) (T : Finset B) :
    (uses R x T).card = ∑ b ∈ T, content R x b := by
  rw [uses,← Nat.cast_id (R.filter _).card,←sum_boole]
  unfold content
  rw [sum_comm]
  exact sum_congr rfl fun i _ => by simp [sum_ite_eq]

theorem prescribed (h : Fintype.card I = ∑ b, ν b) : ∃ x : Word I B, content univ x = ν := by
  let E : I ≃ ((b : B) × Fin (ν b)) :=
    Fintype.equivOfCardEq (by simp [Fintype.card_sigma,h])
  refine ⟨fun i => (E i).1,?_⟩
  funext b
  have e := Equiv.sum_comp E
    (fun t : ((c : B) × Fin (ν c)) => if t.1=b then (1:ℕ) else 0)
  refine e.trans ?_
  rw [Fintype.sum_sigma]
  rw [sum_eq_single_of_mem b (mem_univ _)]
  · simp
  intro a _ ne;simp [ne]

theorem realizable_iff (hn : Fintype.card I = ∑ b, ν b) :
    Realizable I ν μ ↔ FitsContent ν μ := by
  constructor
  · rintro ⟨x,rfl,h⟩ T
    rw [←total_uses]
    exact h T
  intro g
  obtain ⟨x,e⟩ := prescribed hn
  refine ⟨x,e,fun T => ?_⟩
  rw [total_uses,e]
  exact g T

theorem all_codes (hm : Fintype.card I = size μ) (hn : Fintype.card I = ∑ b, ν b)
    (D : AddSubgroup (Word I B → G)) (le : ACode I G μ ν ≤ D) (ge : D ≤ CCode I G μ ν) :
    (D ≠ ⊥ ↔ Nontrivial G ∧ FitsContent ν μ) ∧
    (D ≠ ⊥ → IsLeast {n : ℕ | ∃ f ∈ D, f≠0 ∧ (supp f).card=n} (price μ)) := by
  refine ⟨(criterion hm D le ge).trans (and_congr_right fun _ => realizable_iff hn),fun h => ?_⟩
  obtain ⟨g,r⟩ := (criterion hm D le ge).mp h
  exact minimum hm D le ge r

#print axioms all_codes
end
end Multislice
