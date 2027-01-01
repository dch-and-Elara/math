import Article.FindCycles

namespace Multislice
open Finset Equiv
open scoped Classical symmDiff
noncomputable section
set_option maxHeartbeats 1280000
variable {I B P G : Type} [Fintype I] [Fintype B] [Fintype P] [AddCommGroup G]
    {R K L : Finset I} {S T : Finset (Word I B)} {f : Word I B → G}
    {μ : P → ℕ} {ν : B → ℕ} {a : P} {x y : Word I B}
    {i j : I} {d : ℕ}

/-- The large blocks are removed first, in any nonincreasing order.
Remaining vertices need only support d vertex-disjoint cycles. -/
inductive Packing (A : Lists I B) (x : Word I B) : Finset I → (P → ℕ) → Prop
| tail {R : Finset I} {μ : P → ℕ} (small : ∀ a, μ a≤2)
    (cycles : Circuits R x A (twos μ)) : Packing A x R μ
| more {R K : Finset I} {μ : P → ℕ} (a : P) (ma : Tall μ a) (big : 3≤μ a)
    (sub : K⊆R) (l : K.card=μ a) (inj : Set.InjOn x K)
    (ok : ∀ i∈K, ∀ j∈K, A i (x j))
    (rest : Packing A x (R \ K) (remove μ a)) : Packing A x R μ

variable {A : Lists I B} {c : G}

theorem get_block (v : Valid R μ S f) (op : S.card = price μ) (g : ¬∀ p, μ p≤2) :
    ∃ a, Tall μ a ∧ 3≤μ a ∧ ∃ K, Block R S f K ∧ K.card=μ a := by
  push Not at g
  obtain ⟨u,h⟩ := g
  have pos : 0 < size μ := (by omega : 0<μ u).trans_le
    (single_le_sum (f:=μ) (fun _ _ => Nat.zero_le _) (mem_univ u))
  obtain ⟨a,t,_⟩ := top_exists pos
  have n : 3 ≤ μ a := h.trans_le (t _)
  obtain ⟨W,b,k⟩ := (necessity v op).strong.fam _ n
  have e : 0<number μ (μ a) := card_pos.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  obtain ⟨K,s⟩ := card_pos.mp (k.trans_gt e)
  exact ⟨a,t,n,K,b.blocks _ s⟩

theorem pack (v : Valid R μ S f) (op : S.card=price μ) (hx : x∈S)
    (lists : Allowed A S) : Packing A x R μ := by
  induction R using WellFounded.induction (measure (fun T : Finset I => T.card)).wf generalizing S μ with
  | h R ih =>
    by_cases sm : ∀ a, μ a≤2
    · have t : Tail R S f (twos μ) :=
        ⟨v.const,v.fixed,v.nz,tail_marginals v sm,op.trans (two_price sm)⟩
      exact .tail sm (t.cube.some.pattern.find hx lists)
    obtain ⟨a,t,g,K,b,l⟩ := get_block v op sm
    refine .more a t g b.inc l (b.distinct hx) ?_ ?_
    · intro i hi j hj
      have e : x j∈letters S i := by rw [←b.fills hx hi];exact mem_image_of_mem _ hj
      obtain ⟨y,hy,q⟩ := mem_image.mp e
      rw [←q];exact lists y hy i
    have lt : (R \ K).card < R.card := by
      rw [card_sdiff_of_subset b.inc];have := card_le_card b.inc;omega
    exact ih _ lt (v.peel b hx l) (peel_optimal op b hx l) (mem_pin.mpr ⟨hx,fun _ _ => rfl⟩)
      (fun y h => lists _ (mem_pin.mp h).1)

theorem Packing.realize [Nonempty (I → P)] (h : Packing A x R μ)
    (ax : ∀ i, A i (x i)) (n : c≠0) (len : R.card=size μ) :
    ∃ f : Word I B → G, Built R μ x c f ∧ Allowed A (supp f) := by
  induction h with
  | tail small q =>
    obtain ⟨H,l,r⟩ := q.routes
    obtain ⟨K,E,sub,ke,t⟩ := r.one_wire c
    obtain ⟨y,u,v⟩ := r.design t ax
    obtain ⟨f,g,s⟩ := u.realize small len (ke.trans l) sub n
    refine ⟨f,g,?_⟩
    rw [s]
    intro w m i
    obtain ⟨z,_,rfl⟩ := mem_image.mp m
    unfold choices;split
    · exact ax _
    exact v _
  | @more R K μ a ma big sub l inj ok _ ih =>
    obtain ⟨f,g,s⟩ := ih (by rw [card_sdiff_of_subset sub,len,l,←remove_sum μ a,Nat.add_sub_cancel])
    obtain ⟨b,e⟩ := g.grow n sub l inj
    refine ⟨_,b,?_⟩
    rw [e]
    intro y m i
    obtain ⟨σ,u,hu,rfl⟩ := grow_mem.mp m
    by_cases p : i∈K
    · have k := (σ ⟨i,p⟩).property
      rw [move_in σ _ p,g.fixed _ hu _ (fun t => (mem_sdiff.mp t).2 k)]
      exact ok i p _ k
    rw [move_out _ _ p];exact s _ hu i

theorem H11b (len : Fintype.card I=size μ) (D : AddSubgroup (Word I B → G))
    (lo : ACode I G μ (content univ x) ≤ D) (hi : D ≤ CCode I G μ (content univ x))
    (ax : ∀ i, A i (x i)) (n : c≠0) :
    (∃ f∈D, f x=c ∧ (supp f).card=price μ ∧ Allowed A (supp f)) ↔ Packing A x univ μ := by
  constructor
  · rintro ⟨f,m,k,v,s⟩
    have u := k.trans_ne n
    have nf : f≠0 := fun e => u (congrFun e x)
    exact pack (valid_of len (hi m) nf) v (mem_supp.mpr u) s
  intro r
  let _ := functions_exist len
  obtain ⟨f,g,h⟩ := r.realize ax n (by simpa)
  have e := g.member
  rw [local_full] at e
  exact ⟨f,lo e,g.anchor,g.card,h⟩

#print axioms H11b

end
end Multislice
