import Tower.OldCharacters
import Mathlib.RingTheory.Frobenius
namespace Seven.Tower.SignAction
open Seven.Descent.FirstPair NumberField Seven.Tower.Primes.Data
noncomputable section
variable {N : IntermediateField ℚ L} [FiniteDimensional ℚ N] [IsGalois ℚ N]
local instance : NumberField N := NumberField.of_module_finite ℚ N

theorem prime_above (ι : K →ₐ[ℚ] L) (I : Ideal (𝓞 K)) [I.IsPrime] :
    ∃ P : Ideal O, P.IsPrime ∧ P.comap (reduceTo ι) = I := by
  let _ : Algebra (𝓞 K) O := (reduceTo ι).toAlgebra
  have : Algebra.IsIntegral (𝓞 K) O :=
    ⟨fun x => IsIntegral.tower_top (show IsIntegral ℤ x from Algebra.IsIntegral.isIntegral x)⟩
  apply Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain
  intro x hx
  change reduceTo ι x = 0 at hx
  have h : ι x.val = 0 := congrArg Subtype.val hx
  have e : x = 0 := Subtype.ext (ι.injective (h.trans (map_zero ι).symm))
  rw [e]
  exact I.zero_mem

theorem frob_at (N : IntermediateField ℚ L) [FiniteDimensional ℚ N] [IsGalois ℚ N]
    {p : ℕ} {P : Ideal O} (hp : p.Prime) (pr : P.IsPrime) (ov : (p:O) ∈ P) :
    ∃ σ, AtPrime N p P σ := by
  let I := P.comap (absMap N)
  have hi : I.IsPrime := Ideal.comap_isPrime _ _
  have over : (p:𝓞 N) ∈ I := by rw [Ideal.mem_comap,map_natCast];exact ov
  have nz : I ≠ ⊥ := by
    intro e
    rw [e,Ideal.mem_bot] at over
    exact Nat.cast_ne_zero.mpr hp.ne_zero over
  let _ : Finite ((𝓞 N) ⧸ I) := Ring.HasFiniteQuotients.finiteQuotient nz
  have e : I.under ℤ = Ideal.span {(p:ℤ)} := by
    ext a
    rw [Ideal.under_def,Ideal.mem_comap,Ideal.mem_span_singleton]
    change absMap N (algebraMap ℤ (𝓞 N) a) ∈ P ↔ _
    change absMap N (a : 𝓞 N) ∈ P ↔ _
    rw [map_intCast]
    exact prime_int hp pr ov a
  have card : Nat.card (ℤ ⧸ I.under ℤ) = p := by
    rw [e,Nat.card_congr (Int.quotientSpanNatEquivZMod p).toEquiv,Nat.card_zmod]
  obtain ⟨g,hg⟩ := IsArithFrobAt.exists_of_isInvariant ℤ (N ≃ₐ[ℚ] N) I
  obtain ⟨σ,rfl⟩ := AlgEquiv.restrictNormalHom_surjective L g
  refine ⟨σ,pr,ov,fun x y hx hy => ?_⟩
  let a : N := ⟨x.val,hx⟩
  have ha : IsIntegral ℤ a := (isIntegral_algHom_iff (N.val.restrictScalars ℤ) N.val.injective).mp x.property
  let u : 𝓞 N := ⟨a,ha⟩
  have t : σ.restrictNormal N • u - u ^ Nat.card (ℤ ⧸ I.under ℤ) ∈ I := hg u
  rw [card] at t
  change absMap N _ ∈ P at t
  have h : absMap N (σ.restrictNormal N • u) = y :=
    Subtype.ext ((AlgEquiv.restrictNormal_apply N σ a).trans hy.symm)
  rw [map_sub,map_pow,h] at t
  rw [← map_pow,Ideal.Quotient.eq]
  exact t

/-- A marked prime, not a prescribed automorphism, suffices at each seed. -/
theorem start (N : IntermediateField ℚ L) [FiniteDimensional ℚ N] [IsGalois ℚ N]
    (ι : K →ₐ[ℚ] L) (inside : ∀ x, ι x ∈ N)
    (cyclo : ∃ z : O, IsPrimitiveRoot z 19 ∧ z.val ∈ N) :
    ∃ D : SeedInput N, D.incl = ι := by
  have data (c : Bool) : (principal (initial c)).IsPrime ∧
      (seed c : 𝓞 K) ∈ principal (initial c) := by
    cases c
    · have h := (primesP _).mpr (Or.inl (rfl : principal gammaP = _))
      exact ⟨h.1,by simpa [seed,initial] using h.2⟩
    · have h := (primesQ _).mpr (Or.inl (rfl : principal gammaQ = _))
      exact ⟨h.1,by simpa [seed,initial] using h.2⟩
  have step (c : Bool) : ∃ (g : Aut) (P : Ideal O), AtPrime N (seed c) P g ∧
      P.comap (reduceTo ι) = principal (initial c) := by
    have pr := (data c).1
    obtain ⟨P,hp,h⟩ := prime_above ι (principal (initial c))
    have ov := (data c).2
    rw [← h,Ideal.mem_comap,map_natCast] at ov
    obtain ⟨g,hg⟩ := frob_at N (Fixed.seed_prime c) hp ov
    exact ⟨g,P,hg,h⟩
  choose g hg using step
  exact ⟨⟨ι,inside,g,hg,cyclo⟩,rfl⟩

#print axioms start
end
end Seven.Tower.SignAction
