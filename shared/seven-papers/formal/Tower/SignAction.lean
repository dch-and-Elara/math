import Tower.Fields
import Characters.Table
import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.LinearAlgebra.Basis.VectorSpace

namespace Seven.Tower.SignAction
open Seven.Characters IntermediateField
open Seven.Tower.Primes.Data
noncomputable section

abbrev Aut := L ≃ₐ[ℚ] L
variable {I : Type} (K : IntermediateField ℚ L) (r : I → L)

def realized : Submodule Bit (I → Bit) where
  carrier := {b | ∃ σ ∈ K.fixingSubgroup, ∀ i, σ (r i) = (sign (b i) : L) * r i}
  zero_mem' := ⟨1,K.fixingSubgroup.one_mem,by intro i; simp⟩
  add_mem' := by
    rintro a b ⟨σ,hσ,e⟩ ⟨τ,hτ,d⟩
    refine ⟨σ*τ,K.fixingSubgroup.mul_mem hσ hτ,fun i => ?_⟩
    change σ (τ (r i)) = _
    rw [d,map_mul,map_intCast,e,Pi.add_apply,sign_add,Int.cast_mul]
    ring
  smul_mem' := by
    rintro c a ⟨σ,hσ,e⟩
    rcases bit_cases c with rfl|rfl
    · rw [zero_smul]; exact ⟨1,K.fixingSubgroup.one_mem,by intro i; simp⟩
    · rw [one_smul]; exact ⟨σ,hσ,e⟩

lemma individual (sq : ∀ i, r i ^ 2 ∈ K) {σ : Aut} (hσ : σ ∈ K.fixingSubgroup) :
    ∃ b ∈ realized K r, ∀ i, σ (r i) = (sign (b i) : L) * r i := by
  classical
  let b := fun i => if σ (r i) = r i then (0:Bit) else 1
  have e (i) : σ (r i) = (sign (b i) : L) * r i := by
    have hh : (σ (r i))^2 = r i^2 := by
      rw [← map_pow]; exact (mem_fixingSubgroup_iff K σ).mp hσ _ (sq i)
    unfold b
    split
    · next h => simp [h]
    · next h => simp [(eq_or_eq_neg_of_sq_eq_sq _ _ hh).resolve_left h]
  exact ⟨b,⟨σ,hσ,e⟩,e⟩

lemma prod_sign (b : I → Bit) (s : Finset I) :
    ∏ i ∈ s, (sign (b i) : L) = (sign (∑ i ∈ s, b i) : L) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.prod_insert hi,Finset.sum_insert hi,sign_add,Int.cast_mul,ih]

theorem fixed_product (sq : ∀ i, r i ^ 2 ∈ K) (s : Finset I)
    (zero : ∀ b ∈ realized K r, ∑ i ∈ s, b i = 0) : ∏ i ∈ s, r i ∈ K := by
  rw [← InfiniteGalois.fixedField_fixingSubgroup K]
  rw [mem_fixedField_iff]
  intro σ hσ
  obtain ⟨b,hb,e⟩ := individual K r sq hσ
  rw [map_prod]
  simp only [e,Finset.prod_mul_distrib,prod_sign,zero b hb,sign_zero,Int.cast_one,one_mul]

lemma support_form [Fintype I] (f : (I → Bit) →ₗ[Bit] Bit) :
    ∃ s : Finset I, ∀ b, f b = ∑ i ∈ s, b i := by
  classical
  refine ⟨Finset.univ.filter (fun i => f (Pi.single i 1) = 1),fun b => ?_⟩
  have h : b = ∑ i : I, b i • Pi.single i (1:Bit) := by
    ext j
    rw [Finset.sum_apply,Finset.sum_eq_single j]
    · simp
    · intro i _ ne
      simp [Pi.single_eq_of_ne (Ne.symm ne)]
    · simp
  conv_lhs => rw [h]
  rw [map_sum,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,smul_eq_mul]
  rcases bit_cases (f (Pi.single i 1)) with e|e <;> simp [e]

/-- No Kummer independence assumption. An even relation on all
subproducts descending to the base field suffices for a sign lift. -/
theorem lift [Fintype I] (sq : ∀ i, r i ^ 2 ∈ K) (u : I → Bit)
    (rel : ∀ s : Finset I, ∏ i ∈ s, r i ∈ K → ∑ i ∈ s, u i = 0) :
    u ∈ realized K r := by
  by_contra h
  obtain ⟨f,hf,hs⟩ := Submodule.exists_le_ker_of_notMem (K:=Bit) (p:=realized K r) (v:=u) h
  obtain ⟨s,e⟩ := support_form f
  apply hf
  rw [e]
  exact rel s (fixed_product K r sq s (fun b hb => (e b).symm.trans (hs hb)))

end
#print axioms lift
end Seven.Tower.SignAction
