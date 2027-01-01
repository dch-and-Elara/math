import Article.Thresholds

namespace Multislice
open Finset Equiv
open scoped Classical symmDiff
noncomputable section
set_option maxHeartbeats 1280000
variable {I B P G : Type} [Fintype I] [Fintype B] [Fintype P] [AddCommGroup G]
    {R K L : Finset I} {S T : Finset (Word I B)} {f : Word I B → G}
    {μ : P → ℕ} {ν : B → ℕ} {a : P} {x y : Word I B}
    {i j : I} {d : ℕ}

omit [Fintype I] [Fintype B] in
theorem budget_lb (μ : P → ℕ) (t : ℕ) : min t (size μ) ≤ budget μ t := by
  by_cases h : ∀ a, μ a≤t
  · rw [budget_all _ _ h];exact min_le_right _ _
  push Not at h
  obtain ⟨a,m⟩ := h
  have z := single_le_sum (s:=univ) (f:=fun p => min t (μ p)) (fun _ _ => Nat.zero_le _) (mem_univ a)
  rw [min_eq_left m.le] at z
  exact (min_le_left _ _).trans z

omit [Fintype I] in
theorem distinct_content (len : Fintype.card B=size μ) :
    FitsContent (fun _ : B => 1) μ := by
  intro T
  rw [sum_const,smul_eq_mul,mul_one]
  have h := (Finset.card_le_univ T).trans len.le
  simpa [min_eq_left h] using budget_lb μ T.card

omit [Fintype I] in
theorem regular_exception (len : Fintype.card B=size μ) :
    (fits μ (fun _ : B => 1) 2 ∨ fits μ (fun _ : B => 1) 1) ↔ 1 ≤ twos μ ∧ 1 ≤ ones μ := by
  refine ⟨fun h => h.elim (fun t => t.1.1) (fun t => t.1.1),fun h => .inl ?_⟩
  have p : possible μ 2 := ⟨h,.inl rfl⟩
  obtain ⟨π,k⟩ := upgrade p
  exact ⟨p,(k.fits _).mpr (distinct_content (len.trans k.total.symm))⟩

omit [Fintype I] [Fintype B] in
theorem rigid_if_full_letter (b : B) (h : ν b=budget μ 1) :
    ¬ fits μ ν 2 ∧ ¬ fits μ ν 1 := by
  constructor <;> intro e <;> have k := e.2 {b} <;>
    rw [sum_singleton,card_singleton,h] at k <;> norm_num at k

omit [Fintype I] [Fintype B] in
theorem saturated_shape (b : B) (h : ν b = (univ.filter fun p => 1 ≤ μ p).card) :
    ¬ fits μ ν 2 ∧ ¬ fits μ ν 1 := by
  apply rigid_if_full_letter b
  rw [h,card_filter,budget]
  exact sum_congr rfl fun i _ => by split <;> omega

theorem not_last :
    ∃ g : Word (Fin 3) (Fin 3) → ℤ,
    g∈ACode _ ℤ ![2,1] (fun _ => 1) ∧ (supp g).card=2 ∧ (letters (supp g) 2).card=1 := by
  let b : Fin 3 → Fin 2 := ![0,0,1]
  let x : Word (Fin 3) (Fin 3) := id
  have s : Shape b ![2,1] := by
    intro i
    rw [Finset.card_filter,Fin.sum_univ_three];fin_cases i <;> norm_num [b]
  have v : Placement univ x ![2,1] b := ⟨s,fun _ _ _ _ _ e => e⟩
  have w : content univ x = (fun _ => 1) := by
    funext i; rw [content,Fin.sum_univ_three];fin_cases i <;> norm_num [x]
  refine ⟨_,alt_mem s w 1,?_,?_⟩
  · rw [alt_weight v one_ne_zero,price,Fin.prod_univ_two]
    decide
  rw [alt_orbit v one_ne_zero,active_slot _ v]
  rfl

#print axioms not_last

end
end Multislice
