import Article.Routes

namespace Multislice
open Finset Equiv
open scoped Classical symmDiff
noncomputable section
set_option maxHeartbeats 1280000
variable {I B P G : Type} [Fintype I] [Fintype B] [Fintype P] [AddCommGroup G]
    {R K L : Finset I} {S T : Finset (Word I B)} {f : Word I B → G}
    {μ : P → ℕ} {ν : B → ℕ} {a : P} {x y : Word I B}
    {i j : I} {d : ℕ}

variable {A : Lists I B} {H : Finset (Finset I)} {E : Finset I → Finset I} {c : G}

structure Wiring (H : Finset (Finset I)) (K : Finset I)
    (E : Finset I → Finset I) (c : G) : Prop where
  inj : Set.InjOn E H
  ne : ∀ U∈H, E U ≠ ∅
  contained : ∀ U∈H, E U ⊆ K
  single : c+c≠0 → ∀ U∈H, (E U).card ≤ 1
  basis : ∀ p∈K, ∃ U∈H,E U={p}

omit [Fintype B] [Fintype I] in
theorem Routes.one_wire (h : Routes R x A H) (c : G) :
    ∃ (K : Finset I) (E : Finset I → Finset I), K⊆R ∧ K.card=H.card ∧ Wiring H K E c := by
  let K := H.biUnion toggle
  have T (U) (m : U∈H) : (toggle U).Nonempty ∧ toggle U ⊆ U ∧ (toggle U).card=1 := by
    have g := (h.valid U m).1
    rw [toggle,dite_eq_left g]
    exact ⟨singleton_nonempty _,singleton_subset_iff.mpr g.choose_spec,card_singleton _⟩
  have sub : K⊆R := fun i hi => by
    obtain ⟨U,m,u⟩ := mem_biUnion.mp hi
    exact h.sub _ m ((T _ m).2.1 u)
  have dis : (H:Set (Finset I)).PairwiseDisjoint toggle := by
    intro U m V n t
    exact Disjoint.mono (T _ m).2.1 (T _ n).2.1 (h.dis _ m _ n t)
  have len : K.card=H.card := by
    rw [show K=H.biUnion toggle from rfl,card_biUnion dis,sum_congr rfl (fun U m => (T _ m).2.2)]
    simp
  refine ⟨K,toggle,sub,len,?_,fun U m => (T _ m).1.ne_empty,fun U m j g =>
    mem_biUnion.mpr ⟨U,m,g⟩, fun _ U m => (T _ m).2.2.le,?_⟩
  · intro U m V n eq
    obtain ⟨i,u⟩ := (T _ m).1
    exact h.exclusive m n ((T _ m).2.1 u) ((T _ n).2.1 (eq ▸ u))
  intro i hi
  obtain ⟨U,m,u⟩ := mem_biUnion.mp hi
  obtain ⟨b,e⟩ := card_eq_one.mp (T _ m).2.2
  rw [e,mem_singleton] at u
  exact ⟨U,m,by rw [e,u]⟩

omit [Fintype B] in
theorem Routes.design (h : Routes R x A H) (t : Wiring H K E c) (ax : ∀ i, A i (x i)) :
    ∃ y, Design R K (names H E) x y c ∧ ∀ i, A i (y i) := by
  choose Y same v using fun T : H => (h.valid _ T.property).2
  let y := fun i => if a : ∃ U∈H,i∈U then Y ⟨a.choose,a.choose_spec.1⟩ i else x i
  have e (U) (m : U∈H) (i) (u : i∈U) : y i = Y ⟨U,m⟩ i := by
    have a : ∃ V∈H,i∈V := ⟨U,m,u⟩
    have q : (⟨a.choose,a.choose_spec.1⟩ : H) = ⟨U,m⟩ :=
      Subtype.ext (h.exclusive a.choose_spec.1 m a.choose_spec.2 u)
    unfold y;rw [dite_eq_left a,q]
  refine ⟨y,⟨?_,?_,?_,?_,?_,?_⟩,?_⟩
  · intro i
    unfold names;split
    next m => exact t.contained _ m.choose_spec.1
    exact empty_subset _
  · intro i n
    obtain ⟨U,m,u⟩ := from_name n
    exact h.sub _ m u
  · intro i n
    obtain ⟨U,m,u⟩ := from_name n
    rw [e U m _ u]
    exact (v ⟨U,m⟩ _ u).1
  · intro L ne
    rcases (group (names H E) L).eq_empty_or_nonempty with a|⟨i,hi⟩
    · rw [a];funext b;simp [content]
    have b := mem_group.mp hi
    obtain ⟨U,m,u⟩ := from_name (b.trans_ne ne)
    rw [h.named _ m u] at b
    rw [←b,h.named_group t.inj m (t.ne _ m),same ⟨U,m⟩]
    funext j
    exact sum_congr rfl fun k hk => by rw [e U m k hk]
  · intro n i
    unfold names;split
    next m => exact t.single n _ m.choose_spec.1
    simp
  · intro p m
    obtain ⟨U,n,u⟩ := t.basis p m
    obtain ⟨i,g⟩ := (h.valid U n).1
    exact ⟨i,h.sub _ n g,(h.named _ n g).trans u⟩
  intro i
  unfold y
  split
  next m => exact (v ⟨_,m.choose_spec.1⟩ i m.choose_spec.2).2
  exact ax i

end
end Multislice
