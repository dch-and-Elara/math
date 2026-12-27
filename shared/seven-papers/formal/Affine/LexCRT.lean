import Affine.LexTheorem

open Matrix

namespace Affine.FiniteAlphabet

universe u

/-- Every quotient by a positive power of a maximal ideal is a local ring. -/
theorem maximal_power_quotient_local {A : Type u} [CommRing A] (m : MaximalSpectrum A)
    {n : ℕ} (hn : 0 < n) : IsLocalRing (A ⧸ m.asIdeal ^ n) := by
  let q := Ideal.Quotient.mk (m.asIdeal ^ n)
  have hq : Function.Surjective q := Ideal.Quotient.mk_surjective
  let _ := maximal_power_quotient_nontrivial A m hn
  have he (P : MaximalSpectrum (A ⧸ m.asIdeal ^ n)) :
      m.asIdeal = Ideal.comap q P.asIdeal := by
    have hp : (Ideal.comap q P.asIdeal).IsMaximal := Ideal.comap_isMaximal_of_surjective q hq
    apply m.isMaximal.eq_of_le hp.ne_top
    intro x hx
    apply (hp.isPrime.pow_mem_iff_mem n hn).mp
    change q (x ^ n) ∈ P.asIdeal
    have hz : q (x ^ n) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_mem_pow hx n)
    rw [hz]
    exact P.asIdeal.zero_mem
  have hs : Subsingleton (MaximalSpectrum (A ⧸ m.asIdeal ^ n)) :=
    ⟨fun P Q => MaximalSpectrum.ext_iff.mpr
      (Ideal.comap_injective_of_surjective q hq ((he P).symm.trans (he Q)))⟩
  exact IsLocalRing.of_singleton_maximalSpectrum

/-- Choose one CRT decomposition of a finite ring. Every factor priority and
    every family of per-coordinate factor orders then satisfy Theorem 5. -/
theorem finite_ring_crt_firstMoment (A : Type u) [CommRing A] [Fintype A]
    (I : Type*) [Fintype I] [DecidableEq I] :
    ∃ (T : Type u) (_ : Fintype T) (R : T → Type u) (_ : ∀ t, CommRing (R t))
      (_ : ∀ t, Fintype (R t)) (_ : ∀ t, IsLocalRing (R t)) (e : A ≃+* ∀ t, R t),
      ∀ (_ : LinearOrder T) (O : I → ∀ t, LinearOrder (R t)),
        BooleanFirstMoment (fun i => @LinearOrder.lift' _ _ (factorLex (O i)) e e.injective) := by
  classical
  let _ : IsArtinianRing A := isArtinian_of_finite
  let _ : Fintype (MaximalSpectrum A) := Fintype.ofFinite _
  obtain ⟨n,hn,⟨e⟩⟩ := finite_ring_local_factors A
  let R (t : MaximalSpectrum A) := A ⧸ t.asIdeal ^ n
  let _ (t : MaximalSpectrum A) : Fintype (R t) := Fintype.ofFinite _
  let _ (t : MaximalSpectrum A) : IsLocalRing (R t) := maximal_power_quotient_local t hn
  refine ⟨MaximalSpectrum A,inferInstance,R,inferInstance,inferInstance,inferInstance,e,?_⟩
  intro priority O
  exact boolean_lex_firstMoment_of_equiv (R := R) e O

end Affine.FiniteAlphabet

#print axioms Affine.FiniteAlphabet.maximal_power_quotient_local
#print axioms Affine.FiniteAlphabet.finite_ring_crt_firstMoment
