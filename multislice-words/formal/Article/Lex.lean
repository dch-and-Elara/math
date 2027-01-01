import Article.Listing

namespace Multislice.Hook
open Finset Equiv
open scoped Classical
noncomputable section
set_option maxHeartbeats 1460000
variable {n d : ℕ}

abbrev Sn (n : ℕ) := Perm (Fin n)

def before (σ τ : Sn n) : Prop :=
  ∃ i, (∀ j, j < i → σ j=τ j) ∧ σ i < τ i

instance lexStrict : Std.Irrefl (before (n:=n)) :=
  ⟨fun _ ⟨_,_,h⟩ => lt_irrefl _ h⟩

theorem trans {x y z : Sn n} (h : before x y) (k : before y z) : before x z := by
  obtain ⟨i,e,l⟩ := h
  obtain ⟨j,g,b⟩ := k
  rcases lt_trichotomy i j with t|rfl|t
  · exact ⟨i,fun r p => (e r p).trans (g r (p.trans t)),l.trans_eq (g i t)⟩
  · exact ⟨i,fun r p => (e r p).trans (g r p),l.trans b⟩
  exact ⟨j,fun r p => (e r (p.trans t)).trans (g r p),(e j t).trans_lt b⟩

instance lexTrans : IsTrans (Sn n) before := ⟨fun _ _ _ => trans⟩

theorem wf : WellFounded (before (n:=n)) := Finite.wellFounded_of_trans_of_irrefl _
theorem wf_reverse : WellFounded (fun x y : Sn n => before y x) := by
  let _ : Std.Irrefl (fun x y : Sn n => before y x) := ⟨fun _ => Std.Irrefl.irrefl _⟩
  let _ : IsTrans (Sn n) (fun x y => before y x) := ⟨fun _ _ _ a b => trans b a⟩
  exact Finite.wellFounded_of_trans_of_irrefl _

theorem compare (x y : Sn n) : before x y ∨ x=y ∨ before y x := by
  by_cases e : x=y
  · exact .inr (.inl e)
  let s := univ.filter fun i => x i≠y i
  have ne : s.Nonempty := by
    by_contra! u
    apply e
    apply Equiv.ext
    intro i
    by_contra b
    exact notMem_empty i (u ▸ (mem_filter.mpr ⟨mem_univ _,b⟩ : i∈s))
  let i := s.min' ne
  have h (j) (l : j < i) : x j=y j := by
    by_contra b
    exact l.not_ge (min'_le _ _ (mem_filter.mpr ⟨mem_univ j,b⟩ : j∈s))
  rcases lt_or_gt_of_ne (mem_filter.mp (min'_mem s ne)).2 with a|a
  · exact .inl ⟨i,h,a⟩
  exact .inr (.inr ⟨i,fun t k => (h _ k).symm,a⟩)

theorem first {σ : Sn n} (g : σ≠1) : ∃ i, (∀ j, j < i → σ j=j) ∧ i < σ i := by
  rcases compare σ 1 with ⟨i,h,e⟩|eq|⟨i,h,e⟩
  · change σ i < i at e
    exact (e.ne (σ.injective (h _ e))).elim
  · exact (g eq).elim
  exact ⟨i,fun j k => (h _ k).symm,e⟩

def Increasing (σ : Sn n) (A : Finset (Fin n)) :=
  ∀ i∈A, ∀ j∈A, i < j → σ i < σ j

def Good (d : ℕ) (σ : Sn n) := ∃ A, n-d ≤ A.card ∧ Increasing σ A

def Cylinder (σ : Sn n) (T : Finset (Fin n)) (y : Sn n) := ∀ i∈T, y i=σ i

theorem first_cylinder {σ : Sn n} {A} (a : Increasing σ A) {y : Sn n}
    (h : Cylinder σ (univ \ A) y) (e : σ≠y) : before σ y := by
  let τ := σ⁻¹*y
  have ne : τ≠1 := fun k => e (by simpa [τ] using (congrArg (σ*·) k).symm)
  obtain ⟨i,hi,lt⟩ := first ne
  have outside (j) (k : j∉A) : τ j=j := by
    simp [τ,h j (mem_sdiff.mpr ⟨mem_univ _,k⟩)]
  have ia : i∈A := by by_contra g;exact lt.ne (outside _ g).symm
  have ja : τ i∈A := by
    by_contra g
    exact lt.ne (τ.injective (outside _ g)).symm
  have key (j) : σ (τ j) = y j := by simp [τ]
  exact ⟨i,fun j p => (congrArg σ (hi j p)).symm.trans (key j),(a _ ia _ ja lt).trans_eq (key i)⟩

end
end Multislice.Hook
