import Tower.EulerNorm
import Descent.FirstPairResidues

namespace Seven.Tower.SignAction
open IntermediateField Seven.Tower.Primes.Data Seven.Descent.FirstPair NumberField
noncomputable section

variable {p : ℕ} {P : Ideal O} (ι : K →ₐ[ℚ] L)
def reduceTo : 𝓞 K →+* O where
  toFun := value ι
  map_zero' := Subtype.ext (map_zero ι)
  map_one' := Subtype.ext (map_one ι)
  map_add' _ _ := Subtype.ext (map_add ι _ _)
  map_mul' _ _ := Subtype.ext (map_mul ι _ _)

lemma residue_test [Fact p.Prime] [Fact (¬IsSquare (3 : ZMod p))]
    {g x : 𝓞 K} (r : Reduction p g) (odd : Odd p)
    (h : x^((p*p-1)/2)-1 ∈ principal g) : SquareAt (principal g) x := by
  have e := (r.map_zero_iff _).mpr (Ideal.mem_span_singleton.mp h)
  rw [map_sub,map_pow,map_one,sub_eq_zero] at e
  rw [r.square_iff]
  have hp : Nat.Prime p := Fact.out
  let _ : Finite (k p) := (Nat.card_pos_iff.mp (by rw [residue_card]; exact pow_pos hp.pos _ : 0 < Nat.card (k p))).2
  let _ := Fintype.ofFinite (k p)
  by_cases hc : ringChar (k p) = 2
  · exact FiniteField.isSquare_of_char_two hc _
  by_cases hx : r.map x = 0
  · rw [hx]; exact IsSquare.zero
  rw [FiniteField.isSquare_iff hc hx,← Nat.card_eq_fintype_card,residue_card,pow_two]
  have hh : (p*p)/2 = (p*p-1)/2 := by obtain ⟨a,ha⟩ := odd.mul odd; omega
  rwa [hh]

lemma forces (x : 𝓞 K) (hP : P.IsPrime) (over : (p : O) ∈ P)
    (h : euler p P (value ι x) = false) :
    ∃ I : Ideal (𝓞 K), I.IsPrime ∧ (p : 𝓞 K) ∈ I ∧ x^((p*p-1)/2)-1 ∈ I := by
  refine ⟨P.comap (reduceTo ι),Ideal.comap_isPrime _ _,?_,?_⟩
  · rwa [Ideal.mem_comap,map_natCast]
  · rw [Ideal.mem_comap,map_sub,map_one,map_pow]
    exact (euler_false _).mp h

theorem seedP (hP : P.IsPrime) (over : (797 : O) ∈ P) :
    euler 797 P (value ι gammaQ) = true := by
  apply Bool.eq_true_of_not_eq_false
  intro h
  obtain ⟨I,hi,ho,e⟩ := forces ι gammaQ hP (by exact_mod_cast over : ((797:ℕ) : O) ∈ P) h
  norm_num only [Nat.cast_ofNat] at ho
  rcases (primesP I).mp ⟨hi,ho⟩ with rfl|rfl
  · exact cross_nonsquare.1 (residue_test P₀ ⟨398,rfl⟩ e)
  · exact cross_nonsquare.2.1 (residue_test P₁ ⟨398,rfl⟩ e)

theorem seedQ (hP : P.IsPrime) (over : (1181 : O) ∈ P) :
    euler 1181 P (value ι gammaP) = true := by
  apply Bool.eq_true_of_not_eq_false
  intro h
  obtain ⟨I,hi,ho,e⟩ := forces ι gammaP hP (by exact_mod_cast over : ((1181:ℕ) : O) ∈ P) h
  norm_num only [Nat.cast_ofNat] at ho
  rcases (primesQ I).mp ⟨hi,ho⟩ with rfl|rfl
  · exact cross_nonsquare.2.2.1 (residue_test Q₀ ⟨590,rfl⟩ e)
  · exact cross_nonsquare.2.2.2 (residue_test Q₁ ⟨590,rfl⟩ e)

#print axioms seedP
#print axioms seedQ
end
end Seven.Tower.SignAction
