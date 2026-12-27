import Tower.Fields
import Characters.Table
import Mathlib.FieldTheory.Galois.Basic

namespace Seven.Tower.Primes.Data
open Seven.Radicals Seven.Characters IntermediateField
noncomputable section

variable (D : Data)

lemma generated (n : ℕ) :
    D.K n = IntermediateField.adjoin ℚ (Set.range fun i : Fin n => D.radical i) := by
  apply le_antisymm
  · induction n with
    | zero => exact bot_le
    | succ n ih =>
      change ext (D.K n) (D.radical n) ≤ _
      rw [Seven.Radicals.ext,adjoin_le_iff]
      rintro x (hx | hx)
      · refine (ih.trans (IntermediateField.adjoin.mono ℚ _ _ ?_)) hx
        rintro _ ⟨i,rfl⟩
        exact ⟨i.castSucc,rfl⟩
      · exact subset_adjoin ℚ _ ⟨Fin.last n, (Set.mem_singleton_iff.mp hx).symm⟩
  · apply adjoin_le_iff.mpr
    rintro _ ⟨i,rfl⟩
    exact mem_level _ i.isLt

lemma normal (n : ℕ) : Normal ℚ (D.K n) := by
  apply IntermediateField.normal_iff_forall_map_le.mpr
  intro σ
  rw [map_le_iff_le_comap,D.generated n,adjoin_le_iff]
  rintro _ ⟨i,rfl⟩
  change σ (D.radical i) ∈ (IntermediateField.adjoin ℚ _)
  have h : (σ (D.radical i))^2 = D.radical i ^ 2 := by
    rw [← map_pow,D.sq_radical,σ.commutes]
  have hm : D.radical i ∈ IntermediateField.adjoin ℚ (Set.range fun j : Fin n => D.radical j) :=
    subset_adjoin ℚ _ ⟨i,rfl⟩
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ h with he|he
  · exact he.symm ▸ hm
  · rw [he]; exact IntermediateField.neg_mem _ hm

def z {n : ℕ} (i : Fin n) : D.K n := ⟨D.radical i,mem_level _ i.isLt⟩

lemma zsq {n : ℕ} (i : Fin n) : D.z i ^ 2 = algebraMap ℚ (D.K n) (D.radicand i) := by
  exact Subtype.ext (D.sq_radical i)

def signature {n : ℕ} (σ : D.K n ≃ₐ[ℚ] D.K n) : Cube n := by
  classical
  exact fun i => if σ (D.z i) = D.z i then 0 else 1

lemma action {n : ℕ} (σ : D.K n ≃ₐ[ℚ] D.K n) (i : Fin n) :
    σ (D.z i) = (sign (D.signature σ i) : D.K n) * D.z i := by
  classical
  have h : (σ (D.z i))^2 = D.z i^2 := by rw [← map_pow,D.zsq,σ.commutes]
  unfold signature
  split
  next he => simp [he]
  next he => simp [(eq_or_eq_neg_of_sq_eq_sq _ _ h).resolve_left he]

lemma gen_ext {F : IntermediateField ℚ L} {n : ℕ}
    (hf : F = IntermediateField.adjoin ℚ (Set.range fun i : Fin n => D.radical i))
    (σ τ : F ≃ₐ[ℚ] F)
    (h : ∀ (i : Fin n) (hi : D.radical i ∈ F), σ ⟨_,hi⟩ = τ ⟨_,hi⟩) : σ = τ := by
  subst F
  have he : σ.toAlgHom = τ.toAlgHom := by
    apply IntermediateField.adjoin_algHom_ext
    rintro _ ⟨i,rfl⟩
    exact h i _
  exact AlgEquiv.ext fun x => DFunLike.congr_fun he x

lemma inj (n : ℕ) : Function.Injective (D.signature (n:=n)) := by
  intro σ τ h
  apply D.gen_ext (D.generated n)
  intro i _
  change σ (D.z i) = τ (D.z i)
  rw [D.action σ,D.action τ,h]

lemma bij (avoid : ¬ D.good 85121) (n : ℕ) : Function.Bijective (D.signature (n:=n)) := by
  have hr := (D.tower avoid).2.1 n
  let _ : FiniteDimensional ℚ (D.K n) := Module.finite_of_finrank_pos (by rw [hr]; positivity)
  let _ : Normal ℚ (D.K n) := D.normal n
  let _ : IsGalois ℚ (D.K n) := IsGalois.mk
  apply (Nat.bijective_iff_injective_and_card _).mpr
  refine ⟨D.inj _,?_⟩
  rw [IsGalois.card_aut_eq_finrank,hr,Nat.card_fun,Nat.card_fin]
  simp [Bit,Nat.card_eq_fintype_card,ZMod.card]

lemma signature_mul (avoid : ¬ D.good 85121) {n : ℕ} (σ τ : D.K n ≃ₐ[ℚ] D.K n) :
    D.signature (σ*τ) = D.signature σ + D.signature τ := by
  funext i
  have hn : D.z i ≠ 0 := by
    intro he
    have h : D.radical i = 0 := congrArg Subtype.val he
    exact ((D.tower avoid).2.2.1 i).1 (h.symm ▸ (D.K i).zero_mem)
  apply sign_injective
  apply (Int.cast_injective (α := D.K n))
  apply mul_right_cancel₀ hn
  rw [← D.action,AlgEquiv.mul_apply,D.action τ,map_mul,map_intCast,D.action σ,
    Pi.add_apply,sign_add,Int.cast_mul]
  ring

def galoisCube (avoid : ¬ D.good 85121) (n : ℕ) :
    (D.K n ≃ₐ[ℚ] D.K n) ≃* Multiplicative (Cube n) where
  toEquiv := Equiv.ofBijective D.signature (D.bij avoid n)
  map_mul' := D.signature_mul avoid

end
#print axioms galoisCube
end Seven.Tower.Primes.Data
