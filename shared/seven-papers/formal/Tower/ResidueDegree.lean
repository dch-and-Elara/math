import Tower.Marked

namespace Seven.Tower.SignAction
open Seven.Descent.FirstPair NumberField Seven.Tower.Primes.Data IsDedekindDomain
noncomputable section

lemma card_two {p : ℕ} [Fact p.Prime] (R : Type) [Field R] [Finite R] [CharP R p]
    (all : ∀ x : R, x^(p*p) = x) (some : ∃ x : R, x^p ≠ x) :
    Nat.card R = p^2 := by
  let _ : Algebra (ZMod p) R := (ZMod.castHom (dvd_refl p) R).toAlgebra
  let f := FiniteField.frobeniusAlgHom (ZMod p) R
  have hf (x : R) : f x = x^p := by
    simp [f,ZMod.card]
  have h2 : f^2 = 1 := by
    ext x
    rw [pow_two,AlgHom.mul_apply,hf,hf,← pow_mul,all,AlgHom.one_apply]
  obtain ⟨t,ht⟩ := some
  have hn : f ≠ 1 := by
    intro h
    apply ht
    rw [← hf,h,AlgHom.one_apply]
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have he := orderOf_eq_prime h2 hn
  have hr : Module.finrank (ZMod p) R = 2 :=
    (FiniteField.orderOf_frobeniusAlgHom (ZMod p) R).symm.trans he
  let _ := Fintype.ofFinite R
  rw [Nat.card_eq_fintype_card,Module.card_eq_pow_finrank (K := ZMod p),hr,ZMod.card]

variable {N : IntermediateField ℚ L} [IsGalois ℚ N] {p : ℕ} {P : Ideal O}
namespace Fixed
variable (T : Fixed N)
def contracted (P : Ideal O) : Ideal (𝓞 K) := P.comap (reduceTo T.incl)

theorem degree {c : Bool} (h : AtPrime N p P (T.frob c))
    (hp : p.Prime) (big : 3 < p) :
    Ideal.absNorm (T.contracted P) = p^2 := by
  let I := T.contracted P
  have pr : P.IsPrime := h.1
  have hi : I.IsPrime := Ideal.comap_isPrime _ _
  have over : (p:𝓞 K) ∈ I := by
    change reduceTo T.incl (p:𝓞 K) ∈ P
    rw [map_natCast];exact h.2.1
  have ne : I ≠ ⊥ := by
    intro e
    rw [e,Ideal.mem_bot] at over
    exact Nat.cast_ne_zero.mpr hp.ne_zero over
  let R := (𝓞 K) ⧸ I
  have : I.IsMaximal := hi.isMaximal ne
  let _ : Field R := Ideal.Quotient.field I
  let _ : Infinite (𝓞 K) := Infinite.of_injective (fun n : ℕ => (n : 𝓞 K)) Nat.cast_injective
  let _ : Finite R := Ring.HasFiniteQuotients.finiteQuotient ne
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : CharP R p := (CharP.charP_iff_prime_eq_zero hp).mpr (by
    rw [← map_natCast (Ideal.Quotient.mk I)]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr over)
  rw [Ideal.absNorm_eq_natCard]
  apply card_two R
  · intro x
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [← map_pow,Ideal.Quotient.eq]
    change reduceTo T.incl (x^(p*p)-x) ∈ P
    rw [map_sub,map_pow,← Ideal.Quotient.eq,map_pow]
    have e := h.two (x := value T.incl x) (T.inside _) (closed _ (T.inside _))
    rw [show act (T.frob c) (act (T.frob c) (value T.incl x)) = value T.incl x
      from Subtype.ext (T.invol c _)] at e
    exact e.symm
  · refine ⟨Ideal.Quotient.mk I s,?_⟩
    intro e
    rw [← map_pow,Ideal.Quotient.eq] at e
    change reduceTo T.incl (s^p-s) ∈ P at e
    rw [map_sub,map_pow,← Ideal.Quotient.eq,map_pow] at e
    have hs := h.2.2 (value T.incl s) (-value T.incl s) (T.inside _) (T.flip c).symm
    rw [map_neg] at hs
    have zero : (2:O)*value T.incl s ∈ P := by
      rw [two_mul,← Ideal.Quotient.eq_zero_iff_mem,map_add,← neg_eq_iff_add_eq_zero]
      exact hs.trans e
    have two : (2:O) ∉ P := by simpa using nonzero hp pr h.2.1 Nat.prime_two (by omega)
    have sm := (pr.mem_or_mem zero).resolve_left two
    have t := P.mul_mem_right (value T.incl s) sm
    change reduceTo T.incl s * reduceTo T.incl s ∈ P at t
    rw [← map_mul,s_sq,map_ofNat] at t
    exact nonzero hp pr h.2.1 (show Nat.Prime 3 by decide) (by omega) (by simpa using t)

end Fixed
#print axioms Fixed.degree
end
end Seven.Tower.SignAction
