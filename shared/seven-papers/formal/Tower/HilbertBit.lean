import Tower.SeedAction

namespace Seven.Tower.SignAction
open Seven.Descent.FirstPair NumberField Seven.Tower.Primes.Data IsDedekindDomain
noncomputable section

def nonsquare (I : Ideal (𝓞 K)) (x : 𝓞 K) : Bool := by
  classical
  exact decide (¬ SquareAt I x)

theorem finite_euler {p : ℕ} (hp : Nat.Prime p) (big : 3 < p)
    {I : Ideal (𝓞 K)} (hi : I.IsPrime) (ov : (p:𝓞 K) ∈ I)
    (card : Ideal.absNorm I = p^2) (x : 𝓞 K) (unit : x ∉ I) :
    SquareAt I x ↔ x^((p*p-1)/2)-1 ∈ I := by
  let R := (𝓞 K) ⧸ I
  have ne : I ≠ ⊥ := by
    intro e
    rw [e,Ideal.mem_bot] at ov
    exact Nat.cast_ne_zero.mpr hp.ne_zero ov
  have : I.IsMaximal := hi.isMaximal ne
  let _ : Field R := Ideal.Quotient.field I
  let _ : Finite R := Ring.HasFiniteQuotients.finiteQuotient ne
  let _ := Fintype.ofFinite R
  let _ : CharP R p := (CharP.charP_iff_prime_eq_zero hp).mpr (by
    rw [← map_natCast (Ideal.Quotient.mk I)]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ov)
  have hc : ringChar R ≠ 2 := by rw [ringChar.eq R p]; omega
  have nz : Ideal.Quotient.mk I x ≠ 0 := mt Ideal.Quotient.eq_zero_iff_mem.mp unit
  have hc' : Fintype.card R = p^2 := by
    rw [← Nat.card_eq_fintype_card,← Ideal.absNorm_eq_natCard,card]
  have odd := hp.odd_of_ne_two (by omega)
  have hh : (p*p)/2 = (p*p-1)/2 := by obtain ⟨a,ha⟩ := odd.mul odd; omega
  rw [SquareAt,FiniteField.isSquare_iff hc nz,hc',pow_two,hh,
    ← Ideal.Quotient.eq_zero_iff_mem,map_sub,map_one,map_pow,sub_eq_zero]

namespace Fixed
variable {N : IntermediateField ℚ L} [IsGalois ℚ N] (T : Fixed N)

theorem cross_nonsq {p q : ℕ} {P : Ideal O} {c : Bool}
    (h : AtPrime N p P (T.frob c)) (hp : p.Prime) (big : 3 < p)
    (hq : q.Prime) (diff : q ≠ p) (x : 𝓞 K) (nm : Algebra.norm ℚ x.val = (q:ℚ)^2) :
    cross x p = nonsquare (T.contracted P) x := by
  have pr := h.1
  have ov : (p:𝓞 K) ∈ T.contracted P := by
    rw [contracted,Ideal.mem_comap,map_natCast]
    exact h.2.1
  have un : x ∉ T.contracted P := fun hx =>
    unit_at T.incl _ hp (by omega) hq diff h (T.flip c) x nm (P.mul_mem_left _ hx)
  rw [intrinsic T.incl _ T.inside (T.flip c) (T.invol c) h hp
      (hp.odd_of_ne_two (by omega)) hq diff x nm]
  let I := T.contracted P
  have hi : I.IsPrime := Ideal.comap_isPrime _ _
  unfold euler nonsquare
  apply decide_eq_decide.mpr
  apply not_congr
  rw [finite_euler hp big hi ov (T.degree h hp big) x un]
  change _ ↔ reduceTo T.incl (x^((p*p-1)/2)-1) ∈ P
  rw [map_sub,map_one,map_pow,← Ideal.Quotient.eq,map_one,map_pow]
  rfl

end Fixed
#print axioms Fixed.cross_nonsq
end
end Seven.Tower.SignAction
