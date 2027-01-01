import Article.LocalCode

namespace Multislice
open Finset Equiv
open scoped Classical
noncomputable section
set_option maxHeartbeats 1110000

variable {I P : Type} {R K : Finset I} {a : P} {μ : P → ℕ} {b : I → P}

def extend (K : Finset I) (a : P) (b : I → P) := fun i => if i∈K then a else b i
theorem extend_fills (inc : K ⊆ R) (len : K.card=μ a)
    (h : Fills (R \ K) (remove μ a) b) : Fills R μ (extend K a b) := by
  intro t
  have none : ((R \ K).filter fun i => b i=a) = ∅ := by
    rw [←card_eq_zero,h,remove,Function.update_self]
  by_cases e : t=a
  · subst t
    refine (congrArg Finset.card ?_).trans len
    ext i
    by_cases g : i∈K
    · simp [extend,g,inc g]
    have k (r : i∈R) : b i≠a := fun q => by
      have u : i∈((R \ K).filter fun j => b j=a) := mem_filter.mpr ⟨mem_sdiff.mpr ⟨r,g⟩,q⟩
      rw [none] at u;exact notMem_empty _ u
    simp [extend,g]; exact k
  have g := h t
  rw [remove,Function.update_of_ne e] at g
  refine (congrArg Finset.card ?_).trans g
  ext i;rw [mem_filter,mem_filter]
  by_cases l : i∈K
  · simp [extend,l,Ne.symm e]
  simp [extend,l]

def embedPerm (K : Finset I) : Perm K →* Perm I :=
  Perm.ofSubtype (p:=fun i => i∈K)

theorem embedded_mem (inc : K ⊆ R) (a : P) (b : I → P) (σ : Perm K) :
    embedPerm K σ ∈ young (label R (extend K a b)) := by
  intro i
  by_cases h : i∈K
  · have e : embedPerm K σ i ∈ K := by
      rw [embedPerm,Perm.ofSubtype_apply_of_mem _ h];exact (σ _).property
    simp [label,inc h,inc e,extend,h,e]
  rw [embedPerm,Perm.ofSubtype_apply_of_not_mem _ h]

theorem lifted_mem (a : P) (τ : young (label (R \ K) b)) :
    τ.val ∈ young (label R (extend K a b)) := by
  intro i
  by_cases h : i∈R \ K
  · obtain ⟨v,e⟩ := label_moves τ h
    obtain ⟨r,n⟩ := mem_sdiff.mp h
    obtain ⟨p,q⟩ := mem_sdiff.mp v
    simp [label,r,p,extend,n,q,e]
  rw [label_fixes τ h]

variable [Fintype I] [Fintype P]

def combine (inc : K ⊆ R) (b : I → P) (a : P) :
    (Perm K × young (label (R \ K) b)) → young (label R (extend K a b)) :=
  fun p => ⟨p.2.val * embedPerm K p.1,
    Subgroup.mul_mem _ (lifted_mem a p.2) (embedded_mem inc a b p.1)⟩

omit [Fintype I] [Fintype P] in
theorem combine_inj (inc : K ⊆ R) (b : I → P) (a : P) :
    Function.Injective (combine inc b a) := by
  rintro ⟨σ,t⟩ ⟨ρ,u⟩ h
  have e : t.val * embedPerm K σ = u.val * embedPerm K ρ := congrArg Subtype.val h
  have p : σ = ρ := by
    apply Equiv.ext
    intro i
    have eq := DFunLike.congr_fun e i.val
    rw [Perm.mul_apply,Perm.mul_apply,embedPerm,Perm.ofSubtype_apply_coe,Perm.ofSubtype_apply_coe,
      label_fixes t (by simp [(σ i).property]),label_fixes u (by simp [(ρ i).property])] at eq
    exact Subtype.ext eq
  subst ρ
  exact Prod.ext rfl (Subtype.ext (mul_right_cancel e))

theorem product_perms (inc : K ⊆ R) (len : K.card=μ a)
    (h : Fills (R \ K) (remove μ a) b) : Function.Bijective (combine inc b a) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨combine_inj _ _ _,?_⟩
  rw [Fintype.card_prod,Fintype.card_perm,Fintype.card_coe,label_count h,
    label_count (extend_fills inc len h),len,remove_cost]

end
end Multislice
