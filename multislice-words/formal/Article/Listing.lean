import Article.TailSpan

namespace Multislice
open Finset Equiv
open scoped Classical
noncomputable section
set_option maxHeartbeats 1170000

variable {I B P G : Type} [Fintype I] [Fintype P] [AddCommGroup G]
    {R K : Finset I} {S : Finset (Word I B)} {f : Word I B → G}
    {μ : P → ℕ} {ν : B → ℕ} {x : Word I B}

theorem Block.array_factor (A : Block R S f K) (hx : x∈S) :
    array S f = altOp K (array (pin S K x) f) := by
  rw [array,A.factor_sum hx,array,map_sum,sum_comm]
  refine sum_congr rfl fun y hy => ?_
  rw [dot_op]
  refine sum_congr rfl fun σ _ => ?_
  rw [(A.permute σ (mem_pin.mp hy).1).2]

/-- The unconditioned list of products. A terminal pattern specifies the
bit forms, their separating coordinates, the total content and signs.
Every strip is a whole, independently permutable signed block.
This definition does not use any code-membership or weight predicate. -/
inductive Listed (f : Word I B → G) : Finset I → (P → ℕ) → Finset (Word I B) → Prop
| binary {R : Finset I} {μ : P → ℕ} {S : Finset (Word I B)}
    (small : ∀ a, μ a ≤ 2) (C : Pattern R S f (twos μ)) : Listed f R μ S
| strip {R : Finset I} {μ : P → ℕ} {S : Finset (Word I B)} {K : Finset I} {x : Word I B}
    (a : P) (tall : Tall μ a) (big : 3 ≤ μ a) (A : Block R S f K)
    (len : K.card=μ a) (hx : x∈S)
    (rest : Listed f (R \ K) (remove μ a) (pin S K x)) : Listed f R μ S

omit [Fintype I] in
theorem Classified.listed (h : Classified f R μ S) : Listed f R μ S := by
  induction h with
  | binary small c => exact Listed.binary small c.pattern
  | strip a t g A e m _ ih => exact Listed.strip a t g A e m ih

omit [Fintype I] in
theorem Listed.card (h : Listed f R μ S) : S.card = price μ := by
  induction h with
  | binary small C => exact C.weight.trans (two_price small).symm
  | strip a _ _ A e m _ ih => rw [A.count m,ih,e,remove_cost]

omit [Fintype I] in
theorem Pattern.point {d} (C : Pattern R S f d) {z} (h : z⊆C.K) : C.w z∈S := by
  apply (congrArg (fun T => C.w z∈T) C.support).mpr
  exact mem_image.mpr ⟨z,mem_powerset.mpr h,rfl⟩

theorem Listed.span [Nonempty (I → P)] (h : Listed f R μ S)
    (len : R.card=size μ) (fix : ∀ x∈S, content univ x=ν) :
    array S f ∈ localCode R G μ ν := by
  induction h with
  | binary small C =>
    refine C.span small len rfl (fix _ ?_)
    exact C.point (empty_subset _)
  | strip a t g A e m _ ih =>
    rw [A.array_factor m]
    apply add_block A.inc e
    refine ih ?_ (fun x hx => fix x (mem_pin.mp hx).1)
    rw [card_sdiff_of_subset A.inc,len,e,←remove_sum _ a,Nat.add_sub_cancel]

theorem functions_exist (len : Fintype.card I=size μ) : Nonempty (I → P) := by
  cases isEmpty_or_nonempty P with
  | inr h => infer_instance
  | inl h =>
    have z : Fintype.card I = 0 := by simpa [size] using len
    let _ := Fintype.card_eq_zero_iff.mp z
    exact ⟨isEmptyElim⟩

variable [Fintype B]

def ProductForm (μ : P → ℕ) (ν : B → ℕ) (f : Word I B → G) :=
  (∀ x, f x≠0 → content univ x=ν) ∧ Listed f univ μ (supp f)

theorem H10_backward (len : Fintype.card I = size μ) (h : ProductForm μ ν f) :
    f∈ACode I G μ ν ∧ (supp f).card = price μ := by
  let _ := functions_exist len
  have e := h.2.span (by simpa using len) (ν:=ν) (fun x u => h.1 x (mem_supp.mp u))
  rw [local_full,reconstruct] at e
  exact ⟨e,h.2.card⟩

theorem H10 (len : Fintype.card I = size μ) (D : AddSubgroup (Word I B → G))
    (a : ACode I G μ ν ≤ D) (b : D ≤ CCode I G μ ν) :
    (f∈D ∧ (supp f).card = price μ) ↔ ProductForm μ ν f := by
  constructor
  · rintro ⟨k,v⟩
    exact ⟨(b k).1,(H10_forward len (b k) v).1.listed⟩
  intro h
  have e := H10_backward len h
  exact ⟨a e.1,e.2⟩

#print axioms H10
end
end Multislice
