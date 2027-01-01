import Article.MatrixEval

namespace Multislice
open Finset Equiv
open scoped Classical symmDiff
noncomputable section
set_option maxHeartbeats 1280000
variable {I B P G : Type} [Fintype I] [Fintype B] [Fintype P] [AddCommGroup G]
    {R K L : Finset I} {S T : Finset (Word I B)} {f : Word I B → G}
    {μ : P → ℕ} {ν : B → ℕ} {a : P} {x y : Word I B}
    {i j : I} {d : ℕ}

def grow (K : Finset I) (S : Finset (Word I B)) :=
  (univ ×ˢ S).image fun p : Perm K × Word I B => move p.1 p.2

omit [Fintype B] in
@[simp] theorem grow_mem {K : Finset I} {S : Finset (Word I B)} {x} :
    x∈grow K S ↔ ∃ (σ : Perm K) (y : Word I B), y∈S ∧ move σ y=x := by
  simp [grow]

def FixedOn (S : Finset (Word I B)) (K : Finset I) (x : Word I B) :=
  ∀ y∈S, ∀ i∈K, y i=x i

omit [Fintype I] [Fintype B] in
theorem orbit_inj (fixed : FixedOn S K x) (inj : Set.InjOn x K)
    {u v : Word I B} (hu : u∈S) (hv : v∈S) {σ τ : Perm K}
    (e : move σ u=move τ v) : σ=τ ∧ u=v := by
  have q : σ = τ := by
    apply Equiv.ext
    intro i
    apply Subtype.ext
    apply inj (σ i).property (τ i).property
    have eq := congrFun e i.val
    rw [move_in _ _ i.property,move_in _ _ i.property] at eq
    exact (fixed _ hu _ (σ i).property).symm.trans (eq.trans (fixed _ hv _ (τ i).property))
  subst τ
  exact ⟨rfl,by simpa only [←move_mul,mul_inv_cancel,move_one] using congrArg (move σ⁻¹) e⟩

omit [Fintype B] in
theorem grow_card (fixed : FixedOn S K x) (inj : Set.InjOn x K) :
    (grow K S).card=K.card.factorial*S.card := by
  rw [grow,card_image_iff.mpr _,card_product,card_univ,Fintype.card_perm,Fintype.card_coe]
  rintro ⟨σ,u⟩ hu ⟨τ,v⟩ hv e
  obtain ⟨a,b⟩ := orbit_inj fixed inj (mem_product.mp hu).2 (mem_product.mp hv).2 (σ:=σ) (τ:=τ) e
  exact Prod.ext a b

theorem grow_eval (fixed : FixedOn (supp f) K x) (inj : Set.InjOn x K)
    (σ : Perm K) (hy : y∈supp f) :
    altOp K f (move σ y) = twists σ (f y) := by
  rw [apply_op,sum_eq_single_of_mem σ (mem_univ _)]
  · rw [←move_mul,mul_inv_cancel,move_one,twist_embed]
  intro τ _ ne
  by_cases h : f (move τ⁻¹ (move σ y))=0
  · simp [h,twists]
  have u := (cancel_move τ (move σ y) (move τ⁻¹ (move σ y))).mp rfl
  exact (ne (orbit_inj fixed inj (mem_supp.mpr h) hy u.symm).1).elim

theorem grow_support (fixed : FixedOn (supp f) K x) (inj : Set.InjOn x K) :
    supp (altOp K f) = grow K (supp f) := by
  ext z
  rw [mem_supp,grow_mem]
  constructor
  · intro h
    by_contra m
    apply h
    rw [apply_op]
    apply sum_eq_zero
    intro σ _
    have e : f (move σ⁻¹ z)=0 := by
      by_contra n
      exact m ⟨σ,_,mem_supp.mpr n,((cancel_move _ _ _).mp rfl).symm⟩
    simp [twists,e]
  rintro ⟨σ,y,hy,rfl⟩
  rw [grow_eval fixed inj _ hy]
  exact twist_ne _ (mem_supp.mp hy)

omit [Fintype B] in
theorem grow_out (K : Finset I) (S : Finset (Word I B)) (n : i∉K) :
    letters (grow K S) i = letters S i := by
  ext b
  simp only [letters,mem_image,grow_mem]
  constructor
  · rintro ⟨_,⟨σ,z,m,rfl⟩,e⟩;exact ⟨z,m,(move_out σ _ n).symm.trans e⟩
  rintro ⟨z,m,e⟩
  exact ⟨z,⟨1,z,m,move_one z⟩,e⟩

omit [Fintype B] in
theorem grow_in (fixed : FixedOn S K x) (hx : x∈S) (m : i∈K) :
    letters (grow K S) i = K.image x := by
  ext b
  simp only [letters,mem_image,grow_mem]
  constructor
  · rintro ⟨_,⟨σ,z,k,rfl⟩,e⟩
    rw [move_in _ _ m] at e
    exact ⟨_,(σ ⟨i,m⟩).property,(fixed z k _ (σ ⟨i,m⟩).property).symm.trans e⟩
  rintro ⟨j,k,rfl⟩
  exact ⟨_,⟨swap (⟨i,m⟩:K) ⟨j,k⟩,x,hx,rfl⟩,by rw [move_in _ _ m,swap_apply_left]⟩

omit [Fintype B] in
theorem factor_support (A : Block R S f K) (hx : x∈S) : S = grow K (pin S K x) := by
  ext y
  rw [grow_mem]
  constructor
  · intro hy
    obtain ⟨z,m,σ,e⟩ := A.recover hx _ hy
    exact ⟨σ,z,m,e⟩
  rintro ⟨σ,z,m,rfl⟩
  exact (A.permute σ (mem_pin.mp m).1).1

end
end Multislice
