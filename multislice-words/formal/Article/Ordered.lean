import Article.MatrixEval

namespace Multislice.Hook
open Finset Equiv
open scoped Classical
noncomputable section
variable {n d : ℕ} (R : Type) [Ring R]

/-- A word in the possibly noncommuting coordinate variables. Every evaluated
entry is 0 or 1, so even intervening scalars commute with each entry. -/
def wordValue (w : List (Var n)) (x : Sn n) : R :=
  (w.map (fun i => if x i.1 = i.2 then (1:R) else 0)).prod

theorem word_eval (w : List (Var n)) (x : Sn n) :
    wordValue R w x = if ∀ a ∈ w, x a.1 = a.2 then 1 else 0 := by
  induction w with
  | nil => simp [wordValue]
  | cons a w ih =>
    change (if x a.1 = a.2 then (1:R) else 0) * wordValue R w x = _
    rw [ih]
    by_cases h : x a.1 = a.2 <;> simp [h]

def ordered (n d : ℕ) : Submodule R (Sn n → R) :=
  Submodule.span R {f | ∃ w : List (Var n), w.length ≤ d ∧ f = wordValue R w}

theorem H12_ordered : ordered R n d = checks R n d := by
  rw [←equality R]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨w,small,rfl⟩
    by_cases h : ∃ x : Sn n, ∀ a ∈ w, x a.1 = a.2
    · obtain ⟨x,hx⟩ := h
      let T := w.toFinset.image Prod.fst
      have e : wordValue R w = indicator R x T := by
        funext y
        rw [word_eval,indicator]
        have he : (∀ a ∈ w, y a.1 = a.2) ↔ Cylinder x T y := by
          constructor
          · intro p i hi
            obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
            exact (p _ (List.mem_toFinset.mp ha)).trans (hx _ (List.mem_toFinset.mp ha)).symm
          intro p a ha
          exact (p _ (mem_image_of_mem Prod.fst (List.mem_toFinset.mpr ha))).trans (hx _ ha)
        simp only [he]
      rw [e]
      exact generator R x (card_image_le.trans ((List.toFinset_card_le w).trans small))
    have e : wordValue R w = 0 := funext fun x => (word_eval R w x).trans (ite_eq_right fun k => h ⟨x,k⟩)
    rw [e]
    exact Submodule.zero_mem _
  apply Submodule.span_le.mpr
  rintro _ ⟨x,T,small,rfl⟩
  refine Submodule.subset_span ⟨T.toList.map (fun i => (i,x i)),by simpa using small,?_⟩
  funext y
  rw [indicator,word_eval]
  simp [Cylinder]
  congr 1

#print axioms H12_ordered
end
end Multislice.Hook
