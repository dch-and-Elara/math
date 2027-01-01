import Article.Content

namespace Multislice
open Finset Equiv
open scoped Classical
noncomputable section

variable {I P B : Type}
def young (b : I → P) : Subgroup (Perm I) where
  carrier := {σ | ∀ i, b (σ i) = b i}
  one_mem' _ := rfl
  mul_mem' := by
    intro σ τ s t i
    rw [Perm.mul_apply,s,t]
  inv_mem' := by
    intro σ s i
    exact (s (σ.symm i)).symm.trans (congrArg b (σ.apply_symm_apply i))

theorem stays {b : I → P} (σ : young b) (i : I) : b (σ.val i) = b i := σ.property i

def parts (b : I → P) (σ : young b) : (u : P) → Perm {i // b i=u} :=
  fun _ => σ.val.subtypePerm (fun i => by rw [stays σ])

theorem parts_bijective (b : I → P) : Function.Bijective (parts b) := by
  constructor
  · intro σ τ e
    apply Subtype.ext
    apply Equiv.ext
    intro i
    exact congrArg Subtype.val
      (DFunLike.congr_fun (congrFun e (b i)) (⟨i,rfl⟩ : {j // b j=b i}))
  intro f
  let g (i : I) := (f (b i) ⟨i,rfl⟩).val
  have h (u) (i : {j // b j=u}) : g i.val = (f u i).val := by
    obtain ⟨i,rfl⟩ := i
    rfl
  have sub (i) : b (g i) = b i := (f _ ⟨i,rfl⟩).property
  have bij : Function.Bijective g := by
    constructor
    · intro i j e
      have eb : b i = b j := (sub i).symm.trans ((congrArg b e).trans (sub j))
      have a : f (b j) ⟨i,eb⟩ = f (b j) ⟨j,rfl⟩ := Subtype.ext
        ((h (b j) ⟨i,eb⟩).symm.trans (e.trans (h (b j) ⟨j,rfl⟩)))
      exact congrArg Subtype.val ((f _).injective a)
    intro i
    let z : {j // b j=b i} := ⟨i,rfl⟩
    exact ⟨_,(h _ ((f (b i)).symm z)).trans (congrArg Subtype.val ((f _).apply_symm_apply z))⟩
  refine ⟨⟨Equiv.ofBijective g bij,sub⟩,?_⟩
  funext u
  apply Equiv.ext
  exact fun i => Subtype.ext (h u i)

theorem swap_mem {b : I → P} {i j : I} (e : b i = b j) : Equiv.swap i j ∈ young b := by
  intro z
  rw [Equiv.swap_apply_def]
  split_ifs <;> subst_vars <;> first | exact e | exact e.symm | rfl

theorem swap_sq (i j : I) : (Equiv.swap i j : Perm I) * Equiv.swap i j = 1 := by
  ext x;simp

theorem swap_ne {i j : I} (n : i≠j) : (Equiv.swap i j : Perm I) ≠ 1 :=
  fun e => n (by simpa using (DFunLike.congr_fun e i).symm)

variable [Fintype I] [Fintype P]
def Shape (b : I → P) (μ : P → ℕ) :=
  ∀ u, (univ.filter (fun i => b i=u)).card = μ u

theorem young_card {b : I → P} {μ : P → ℕ} (e : Shape b μ) :
    Fintype.card (young b) = price μ := by
  rw [Fintype.card_congr (Equiv.ofBijective _ (parts_bijective b)),Fintype.card_pi]
  unfold price
  exact prod_congr rfl fun u _ => by rw [Fintype.card_perm,Fintype.card_subtype,e]

theorem shape_len {b : I → P} {μ : P → ℕ} (e : Shape b μ) : Fintype.card I = size μ := by
  have h := sum_fiberwise univ b (fun _ => (1:ℕ))
  unfold Shape at e
  simpa [size,e] using h.symm

theorem no_collision {b : I → P} {μ : P → ℕ} (e : Shape b μ)
    {c : I → ℕ} (h : Forbidden univ μ c) :
    ∃ i j, i≠j ∧ b i=b j ∧ c i=c j := by
  by_contra! k
  obtain ⟨T,q⟩ := h
  let S := univ.filter fun i => c i∈T
  have le (p) : (S.filter fun i => b i=p).card ≤ min T.card (μ p) := by
    apply le_min
    · apply card_le_card_of_injOn c (fun i hi => (mem_filter.mp (mem_filter.mp hi).1).2)
      intro i hi j hj eq
      by_contra n
      exact k _ _ n ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm) eq
    rw [←e]
    exact card_le_card (filter_subset_filter _ (subset_univ S))
  have a := sum_le_sum (s:=univ) (fun p _ => le p)
  have m := sum_fiberwise S b (fun _ => (1:ℕ))
  simp only [sum_const,smul_eq_mul,mul_one] at m
  rw [m] at a
  exact q.not_ge a

end
end Multislice
