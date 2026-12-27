import Affine.FullMixed

open Finset Matrix
namespace Affine.FiniteAlphabet.Full

variable {I α : Type*} [Fintype I] [DecidableEq I] [Fintype α]
set_option linter.unusedSectionVars false

def fill (S : Finset I) (x : I → α) (v : S → α) (i : I) : α :=
  if h : i ∈ S then v ⟨i,h⟩ else x i

@[simp] theorem fill_in (S : Finset I) (x : I → α) (v : S → α) (i : S) :
    fill S x v i = v i := by simp [fill,i.property]

theorem fill_update (S : Finset I) (x : I → α) (v : S → α) (i : S) (a : α) :
    fill S x (Function.update v i a) = Function.update (fill S x v) i.val a := by
  funext k
  by_cases hk : k = i.val
  · subst k; simp
  by_cases h : k ∈ S
  · have hne : (⟨k,h⟩ : S) ≠ i := fun e => hk (congrArg Subtype.val e)
    simp [fill,h,hne,hk]
  · simp [fill,h,hk]

theorem fill_swap (S : Finset I) (x : I → α) (v : S → α) (i j : S) :
    fill S x (v ∘ Equiv.swap i j) = fill S x v ∘ Equiv.swap i.val j.val := by
  funext k
  by_cases hi : k = i.val
  · subst k; simp
  by_cases hj : k = j.val
  · subst k; simp
  rw [Function.comp_apply,Equiv.swap_apply_of_ne_of_ne hi hj]
  by_cases h : k ∈ S
  · have hki : (⟨k,h⟩ : S) ≠ i := fun e => hi (congrArg Subtype.val e)
    have hkj : (⟨k,h⟩ : S) ≠ j := fun e => hj (congrArg Subtype.val e)
    simp [fill,h,Equiv.swap_apply_of_ne_of_ne,hki,hkj]
  · simp [fill,h]

def partMap (T : (I → α) → I → α) (S : Finset I) (x : I → α) (v : S → α) (i : S) :=
  T (fill S x v) i

def Respects (M : Matrix I I Bit) (T : (I → α) → I → α) : Prop :=
  ∀ S, ClosedRows M S → ∀ x y, (∀ i ∈ S, x i = y i) → ∀ i ∈ S, T x i = T y i

theorem partMap_injective {M : Matrix I I Bit} {T : (I → α) → I → α}
    (hr : Respects M T) (ht : Function.Surjective T)
    {S B : Finset I} (hB : B ⊆ S) (hS : ClosedRows M S) (hR : ClosedRows M (S \ B))
    (x : I → α) : Function.Injective (partMap T B x) := by
  have restr (y : I → α) (i : S) :
      partMap T S x (fun j => y j) i = T y i :=
    hr S hS _ _ (fun j hj => by simp [fill,hj]) _ i.property
  have sur : Function.Surjective (partMap T S x) := by
    intro v
    obtain ⟨y,hy⟩ := ht (fill S x v)
    exact ⟨fun j => y j,funext fun i => by rw [restr,hy,fill_in]⟩
  intro v w h
  let y := fill B x v
  let z := fill B x w
  have he : (fun i : S => y i) = fun i : S => z i := by
    apply Finite.injective_iff_surjective.mpr sur
    funext i
    rw [restr,restr]
    by_cases hi : i.val ∈ B
    · exact congrFun h ⟨i.val,hi⟩
    · exact hr _ hR y z (fun j hj => by simp [y,z,fill,(mem_sdiff.mp hj).2])
        _ (mem_sdiff.mpr ⟨i.property,hi⟩)
  funext i
  have hh : fill B x v i = fill B x w i := congrFun he ⟨i.val,hB i.property⟩
  simpa only [fill_in] using hh

def patch (S : Finset I) (x y : I → α) (i : I) := if i ∈ S then y i else x i

/-- Eliminate a source component first, preserving every still-needed row. -/
theorem peel {M : Matrix I I Bit} {T : (I → α) → I → α}
    (hr : Respects M T) (F : (I → α) → ℝ)
    (hs : ∀ S, ClosedRows M S → ∀ a ∈ S, ClosedRows M (S \ Affine.component M a) →
      ∀ x, F (patch (Affine.component M a) x (T x)) = F x) :
    ∀ x, F (T x) = F x := by
  have step (S : Finset I) (hS : ClosedRows M S) (x : I → α) :
      F (patch S x (T x)) = F x := by
    induction S using Finset.strongInductionOn generalizing x
    rename_i S ih
    by_cases h : S.Nonempty
    · obtain ⟨a,ha,hR⟩ := source_component M hS h
      let B := Affine.component M a
      let y := patch B x (T x)
      have hy : F y = F x := hs S hS a ha hR x
      have haB : a ∈ B := (mem_component M a a).mpr ⟨.refl,.refl⟩
      have hlt : S \ B ⊂ S := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨sdiff_subset,fun he => ?_⟩
        exact (mem_sdiff.mp (he.symm ▸ ha)).2 haB
      have he : patch (S \ B) y (T y) = patch S x (T x) := by
        funext i
        by_cases hi : i ∈ S
        · by_cases hb : i ∈ B
          · simp [y,patch,hi,hb]
          · have hri : i ∈ S \ B := mem_sdiff.mpr ⟨hi,hb⟩
            simpa only [patch,ite_eq_left hi,ite_eq_left hri] using
              hr (S \ B) hR y x (fun j hj => by simp [y,patch,(mem_sdiff.mp hj).2]) i hri
        · have hb : i ∉ B := fun h' => hi (component_subset M hS ha h')
          simp [patch,y,hi,hb]
      rw [← he,ih _ hlt hR y,hy]
    · rw [not_nonempty_iff_eq_empty] at h
      simp [h,show patch ∅ x (T x) = x by funext i; simp [patch]]
  intro x
  simpa [show patch univ x (T x) = T x by funext i; simp [patch]] using
    step univ (by simp [ClosedRows]) x

end Affine.FiniteAlphabet.Full

#print axioms Affine.FiniteAlphabet.Full.partMap_injective
#print axioms Affine.FiniteAlphabet.Full.peel
