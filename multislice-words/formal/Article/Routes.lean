import Article.Cycles

namespace Multislice
open Finset Equiv
open scoped Classical symmDiff
noncomputable section
set_option maxHeartbeats 1280000
variable {I B P G : Type} [Fintype I] [Fintype B] [Fintype P] [AddCommGroup G]
    {R K L : Finset I} {S T : Finset (Word I B)} {f : Word I B → G}
    {μ : P → ℕ} {ν : B → ℕ} {a : P} {x y : Word I B}
    {i j : I} {d : ℕ}

structure Routes (R : Finset I) (x : Word I B) (A : Lists I B)
    (H : Finset (Finset I)) : Prop where
  sub : ∀ T∈H, T⊆R
  valid : ∀ T∈H, Route A x T
  dis : ∀ T∈H, ∀ W∈H, T≠W → Disjoint T W

def Circuits (R : Finset I) (x : Word I B) (A : Lists I B) (d : ℕ) :=
  ∃ H : Finset (Finset I), H.card=d ∧
    (∀ T∈H, T⊆R ∧ Cycle A x T) ∧ ∀ T∈H, ∀ W∈H, T≠W → Disjoint T W

variable {A : Lists I B} {H : Finset (Finset I)}

omit [Fintype B] in
theorem Routes.circuits (h : Routes R x A H) : Circuits R x A H.card := by
  choose W sub v using fun t : H => (h.valid _ t.property).cycle
  have dis {a b : H} (ne : a≠b) : Disjoint (W a) (W b) :=
    Disjoint.mono (sub a) (sub b) (h.dis _ a.property _ b.property (fun e => ne (Subtype.ext e)))
  have inj : Function.Injective W := by
    intro i j e
    by_contra ne
    obtain ⟨p,k⟩ := (v i).route.1
    exact disjoint_left.mp (dis ne) k (e ▸ k)
  refine ⟨H.attach.image W,by rw [card_image_of_injective _ inj,card_attach],?_,?_⟩
  · intro t m
    obtain ⟨a,_,rfl⟩ := mem_image.mp m
    exact ⟨(sub _).trans (h.sub _ a.property),v a⟩
  intro t m z n ne
  obtain ⟨a,_,rfl⟩ := mem_image.mp m
  obtain ⟨b,_,rfl⟩ := mem_image.mp n
  exact dis fun e => ne (congrArg W e)

omit [Fintype B] in
theorem Circuits.routes (h : Circuits R x A d) : ∃ H : Finset (Finset I), H.card=d ∧ Routes R x A H := by
  obtain ⟨H,l,k,t⟩ := h
  exact ⟨H,l,fun _ a => (k _ a).1,fun _ a => (k _ a).2.route,t⟩

omit [Fintype B] [Fintype I] in
theorem Routes.exclusive (h : Routes R x A H) {U V} (s : U∈H) (t : V∈H)
    {i} (a : i∈U) (b : i∈V) : U=V := by
  by_contra ne
  exact disjoint_left.mp (h.dis _ s _ t ne) a b

def names (H : Finset (Finset I)) (E : Finset I → Finset I) (i : I) :=
  if m : ∃ T∈H, i∈T then E m.choose else ∅

omit [Fintype B] [Fintype I] in
theorem Routes.named (h : Routes R x A H) (E : Finset I → Finset I)
    {U} (m : U∈H) (u : i∈U) : names H E i=E U := by
  have v : ∃ T∈H, i∈T := ⟨U,m,u⟩
  rw [names,dite_eq_left v,h.exclusive v.choose_spec.1 m v.choose_spec.2 u]

omit [Fintype B] [Fintype I] in
theorem from_name {E : Finset I → Finset I} (u : names H E i ≠ ∅) :
    ∃ T∈H, i∈T := by by_contra n;exact u (dite_eq_right n)

omit [Fintype B] in
theorem Routes.named_group (h : Routes R x A H) {E : Finset I → Finset I}
    (inj : Set.InjOn E H) {U} (m : U∈H) (n : E U ≠ ∅) :
    group (names H E) (E U)=U := by
  ext i
  rw [mem_group]
  refine ⟨fun e => ?_,h.named E m⟩
  obtain ⟨V,t,p⟩ := from_name (e.trans_ne n)
  rw [h.named E t p] at e
  exact inj t m e ▸ p

end
end Multislice
