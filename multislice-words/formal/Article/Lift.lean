import Article.Tight

namespace Multislice
open Finset Equiv
open scoped Classical symmDiff
noncomputable section
set_option maxHeartbeats 1280000
variable {I B P G : Type} [Fintype I] [Fintype B] [Fintype P] [AddCommGroup G]
    {R K L : Finset I} {S T : Finset (Word I B)} {f : Word I B → G}
    {μ : P → ℕ} {ν : B → ℕ} {a : P} {x y : Word I B}
    {i j : I} {d : ℕ}

namespace Pattern
variable (C : Pattern R S f d)

omit [Fintype B] in
theorem rewire {H : Type} [AddCommGroup H] {z : H}
    (e : z+z≠0 → ∀ i, (C.L i).card ≤ 1) :
    Design R C.K C.L (C.w ∅) C.altWord z := by
  refine ⟨C.law.sub,fun i h => (mem_filter.mp ((C.read_active i).mpr h)).1,
    ?_,?_,e,C.basis⟩
  · intro i h
    have k := toggle_mem h
    intro l
    have b := (C.law.reads i _ (empty_subset _) _ (k.1.trans (C.law.sub i))).mp l
    rw [k.2,show bit (C.L i) ∅=0 by simp [bit]] at b;omega
  intro A n
  by_cases m : A∈used R C.L
  · exact C.equal_groups m
  have h : group C.L A=∅ := by
    ext i
    rw [mem_group,iff_false_intro (notMem_empty i),iff_false]
    intro r
    exact m (mem_erase.mpr ⟨n,mem_image.mpr ⟨i,(mem_filter.mp ((C.read_active i).mpr (r.trans_ne n))).1,r⟩⟩)
  rw [h];funext b;simp [content]

omit [Fintype B] in
theorem choice_image :
    C.K.powerset.image (choices C.L (C.w ∅) C.altWord) = S := by
  refine Eq.trans (b:=C.K.powerset.image C.w) ?_ (by convert C.support.symm using 2)
  refine image_congr fun z hz => ?_
  have h := mem_powerset.mp hz
  funext i
  unfold choices
  split
  next e => exact (C.law.reads _ _ (empty_subset _) _ h).mpr (by rw [e];simp [bit])
  next e =>
    have n : C.L i≠∅ := fun t => by simp [t,bit] at e
    obtain ⟨a,b⟩ := toggle_mem n
    exact (C.law.reads _ _ (a.trans (C.law.sub i)) _ h).mpr
      (b.trans (by unfold bit at e ⊢;omega))

end Pattern

def IntegerSupport (R : Finset I) (μ : P → ℕ) (ν : B → ℕ) (S : Finset (Word I B)) :=
  ∃ g ∈ localCode R ℤ μ ν, supp g=S

theorem liftable [Nonempty (I → P)] (k : Listed f R μ S)
    (l : R.card=size μ) (h : ∀ x∈S, content univ x=ν)
    (n : ¬Rich R S (twos μ)) : IntegerSupport R μ ν S := by
  induction k with
  | binary sm C =>
    have e := C.rewire (z:=(1:ℤ)) (fun _ => C.plain.mp n)
    obtain ⟨g,p,s⟩ := e.realize sm l C.card C.inside one_ne_zero
    have t := p.member
    rw [h _ (C.point (empty_subset _))] at t
    exact ⟨g,t,s.trans C.choice_image⟩
  | @strip R μ S K x a _ g A eq m _ ih =>
    have p := (grow_blocks (d:=twos μ) A m (g.trans eq.ge)).2
    rw [p,←(remove_tail g).1] at n
    obtain ⟨y,mem,s⟩ := ih
      (by rw [card_sdiff_of_subset A.inc,l,eq,←remove_sum μ a,Nat.add_sub_cancel])
      (fun z hz => h z (mem_pin.mp hz).1) n
    have fix : FixedOn (supp y) K x := by rw [s];exact fun _ a => (mem_pin.mp a).2
    exact ⟨_,add_block A.inc eq mem,
      (grow_support fix (A.distinct m)).trans ((congrArg (grow K) s).trans (factor_support A m).symm)⟩

omit [Fintype B] in
theorem no_rich_integral {g : Word I B → ℤ} (h : Listed g R μ S) :
    ¬Rich R S (twos μ) := by
  induction h with
  | binary _ C =>
    exact C.plain.mpr (C.law.single (by have := C.nz;omega))
  | strip _ _ t A eq m _ ih =>
    rw [(grow_blocks A m (t.trans eq.ge)).2,←(remove_tail t).1]
    exact ih

theorem integer_iff (len : Fintype.card I = size μ) (h : f∈CCode I G μ ν)
    (e : (supp f).card=price μ) :
    (∃ g∈CCode I ℤ μ ν, supp g=supp f) ↔ ¬Rich univ (supp f) (twos μ) := by
  constructor
  · rintro ⟨g,m,v⟩
    rw [←v]
    exact no_rich_integral (H10_forward len m (by rw [v,e])).1.listed
  intro n
  let _ := functions_exist len
  obtain ⟨g,m,v⟩ := liftable (H10_forward len h e).1.listed (by simpa)
    (fun x hx => h.1 _ (mem_supp.mp hx)) n
  rw [local_full] at m
  exact ⟨g,a_to_c m,v⟩

#print axioms integer_iff

end
end Multislice
