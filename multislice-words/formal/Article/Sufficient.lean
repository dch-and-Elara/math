import Article.Measured

namespace Multislice
open Finset Equiv
open scoped Classical symmDiff
noncomputable section
set_option maxHeartbeats 1280000
variable {I B P G : Type} [Fintype I] [Fintype B] [Fintype P] [AddCommGroup G]
    {R K L : Finset I} {S T : Finset (Word I B)} {f : Word I B → G}
    {μ : P → ℕ} {ν : B → ℕ} {a : P} {x y : Word I B}
    {i j : I} {d : ℕ}

variable {π : P → ℕ} {k : ℕ} {b : I → P} {c : G}

theorem possible_smaller (p : possible μ k) (t : 3≤μ a) : possible (remove μ a) k := by
  unfold possible at *
  rw [(remove_tail t).1,(remove_tail t).2];exact p

theorem small_construction [Nonempty (I → P)] (g : Placement R x π b)
    (len : R.card=size μ) (p : possible μ k) (u : Upgrade μ π k)
    (sm : ∀ a,μ a≤2) (n : c≠0)
    (q : Prop) (crit : q → k=1 ∧ 2≤twos μ ∧ c+c=0) :
    ∃ f, Built R μ x c f ∧ 2*twos μ < (active R (supp f)).card ∧
      (q → Rich R (supp f) (twos μ)) := by
  obtain ⟨H,h,sz,t⟩ := tail_supply g sm u p
  by_cases a : q
  · obtain ⟨e,j,v⟩ := crit a
    rw [ite_eq_left e] at sz
    obtain ⟨K,E,sub,ke,z⟩ := h.extra_wire sz j v
    obtain ⟨f,m,w,l⟩ := measures sm len h z sub ke n
    exact ⟨f,m,by rw [w];exact t,fun _ => l.mpr (by omega)⟩
  obtain ⟨U,r,b,e⟩ : ∃ U : Finset (Finset I), Routes R x (any I B) U ∧
      U.card=twos μ ∧ U.biUnion id=H.biUnion id := by
    by_cases e : k=1
    · have z := p.1.1
      rw [ite_eq_left e] at sz
      obtain ⟨U,s,m,b⟩ := h.merge (by omega)
      exact ⟨U,s,by omega,b⟩
    exact ⟨H,h,by rw [ite_eq_right e,add_zero] at sz;exact sz,rfl⟩
  obtain ⟨K,E,sub,ke,z⟩ := r.one_wire c
  obtain ⟨f,m,w,_⟩ := measures sm len r z sub (ke.trans b) n
  exact ⟨f,m,by rw [w,e];exact t,fun k => (a k).elim⟩

theorem construct_exception [Nonempty (I → P)] (g : Placement R x π b)
    (len : R.card=size μ) (p : possible μ k) (u : Upgrade μ π k) (n : c≠0)
    (q : Prop) (crit : q → k=1 ∧ 2≤twos μ ∧ c+c=0) :
    ∃ f, Built R μ x c f ∧ 2*twos μ < (active R (supp f)).card ∧
      (q → Rich R (supp f) (twos μ)) := by
  induction R using WellFounded.induction (measure (fun R : Finset I => R.card)).wf generalizing π μ with
  | h R ih =>
    by_cases sm : ∀ a, μ a≤2
    · exact small_construction g len p u sm n q crit
    push Not at sm
    obtain ⟨a,h⟩ := sm
    let K := R.filter (fun i => b i=a)
    have sz : K.card=μ a := (g.slots _).trans (u.big a h)
    have sub : K⊆R := filter_subset _ _
    have inj : Set.InjOn x K := fun i hi j hj =>
      g.inj _ (mem_filter.mp hi).1 _ (mem_filter.mp hj).1
        ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)
    have lt : (R \ K).card < R.card := by
      rw [card_sdiff_of_subset sub];have := card_le_card sub;omega
    have e : (R \ K).card=size (remove μ a) := by
      rw [card_sdiff_of_subset sub,len,sz,←remove_sum μ a,Nat.add_sub_cancel]
    obtain ⟨f,m,w,r⟩ := ih _ lt (g.cut a) e (possible_smaller p h) (u.peel h)
      (by rw [(remove_tail h).1];exact crit)
    obtain ⟨y,t⟩ := m.grow n sub sz inj
    have fix : FixedOn (supp f) K x := fun y hy i hi => m.fixed y hy i fun t => (mem_sdiff.mp t).2 hi
    have mem := mem_supp.mpr (m.anchor.trans_ne n)
    refine ⟨_,y,?_,?_⟩
    · rw [t,active_grow sub (h.trans_le sz.ge) fix mem inj,←(remove_tail h).1]
      exact w
    rw [t,rich_grow sub (h.trans_le sz.ge) fix mem inj,←(remove_tail h).1]
    exact r

end
end Multislice
