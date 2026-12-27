import Descent.GlobalFields
import Mathlib.NumberTheory.LegendreSymbol.Basic

namespace Seven.Descent.Global

open NumberField
noncomputable section

variable {a : Side}

abbrev ideal (g : O a) : Ideal (O a) := Ideal.span {g}

theorem cardinal (x : O a) : Nat.card (O a ⧸ ideal x) = (Algebra.norm ℤ x).natAbs := by
  let _ : Infinite (O a) := Infinite.of_injective (fun n : ℕ => (n : O a)) Nat.cast_injective
  rw [← Ideal.absNorm_eq_natCard,ideal,Ideal.absNorm_span_singleton]

theorem norm_abs {x : O a} {n : ℤ} (hn : (x : K a).norm.norm = (n : ℚ)) :
    Ideal.absNorm (ideal x) = n.natAbs := by
  rw [ideal, Ideal.absNorm_span_singleton,show Algebra.norm ℤ x = n from
    Int.cast_injective (α := ℚ) ((norm a x).trans hn)]

theorem lin_prime {x : O a} {n : ℤ} (hn : (x : K a).norm.norm = (n : ℚ))
    (hp : n.natAbs.Prime) : Prime x :=
  Ideal.prime_of_irreducible_absNorm_span (by rw [show Ideal.absNorm (ideal x) = _ from norm_abs hn]
                                              exact hp)

theorem from_field {x : O a} {n : ℤ} (hn : (x : K a).norm.norm = (n : ℚ))
    {L : Type} [Field L] [Finite L] (hc : Nat.card L = n.natAbs)
    (f : (Nontrivial (O a ⧸ ideal x)) → (L →+* O a ⧸ ideal x)) : Prime x := by
  let R := O a ⧸ ideal x
  have he : Nat.card R = Nat.card L := by
    rw [hc,cardinal,show Algebra.norm ℤ x = n from Int.cast_injective (α := ℚ) ((norm a x).trans hn)]
  have hgt : 1 < Nat.card R := he.symm ▸ Finite.one_lt_card
  let _ : Finite R := (Nat.card_pos_iff.mp (by omega : 0 < Nat.card R)).2
  let _ : Nontrivial R := (Finite.one_lt_card_iff_nontrivial).mp hgt
  let φ := f inferInstance
  let e := RingEquiv.ofBijective φ ((Nat.bijective_iff_injective_and_card φ).mpr ⟨φ.injective,he.symm⟩)
  have hm := Ideal.Quotient.maximal_of_isField (ideal x) (e.symm.toMulEquiv.isField (Field.toIsField L))
  have hx : x ≠ 0 := by
    intro h
    have ha := norm_abs hn
    simp [h,ideal,← hc] at ha
    exact (Nat.ne_of_gt Nat.card_pos) ha.symm
  exact (Ideal.span_singleton_prime hx).mp hm.isPrime

theorem qcard {L : Type} [Field L] [Finite L] (b c : L) :
    Nat.card (QuadraticAlgebra L b c) = (Nat.card L)^2 := by
  rw [Nat.card_congr (QuadraticAlgebra.equivProd b c),Nat.card_prod,sq]

theorem quad_prime {p : ℕ} [Fact p.Prime] {x : O a}
    (hn : (x : K a).norm.norm = ((p^2 : ℤ) : ℚ)) (hd : x ∣ (p : O a))
    (u : O a) (b c : ℤ)
    (hir : ∀ r : ZMod p, r^2 ≠ b + c*r)
    (hu : x ∣ u^2 - ((b : O a) + c*u)) : Prime x := by
  let _ : Fact (∀ r : ZMod p, r^2 ≠ b + c*r) := ⟨hir⟩
  let L := QuadraticAlgebra (ZMod p) (b : ZMod p) (c : ZMod p)
  let _ : Finite L := Finite.of_equiv _ (QuadraticAlgebra.equivProd _ _).symm
  apply from_field (L := L) hn (by rw [qcard,Nat.card_eq_fintype_card,ZMod.card]; simp)
  intro h
  let R := O a ⧸ ideal x
  let f := Ideal.Quotient.mk (ideal x)
  have hz : (p : R) = 0 := by
    rw [← map_natCast f]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr hd)
  let _ : CharP R p := (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr hz
  let _ : Algebra (ZMod p) R := (ZMod.castHom (dvd_refl p) R).toAlgebra
  refine (QuadraticAlgebra.lift (R := ZMod p) ⟨f u, ?_⟩).toRingHom
  have h' := Ideal.Quotient.eq_zero_iff_mem.mpr (show _ ∈ ideal x from Ideal.mem_span_singleton.mpr hu)
  simpa [Algebra.smul_def,f,map_intCast,sub_eq_zero,sq] using h'

theorem ns {p : ℕ} [Fact p.Prime] (c : ZMod p) (h : c ≠ 0) (hc : c^(p/2) ≠ 1) :
    ¬ IsSquare c := mt (ZMod.euler_criterion p h).mp hc

theorem from_ns {p : ℕ} [Fact p.Prime] {b : ℤ} (h : ¬ IsSquare (b : ZMod p)) :
    ∀ r : ZMod p, r^2 ≠ b + (0 : ℤ)*r := by
  intro r hr
  simp only [Int.cast_zero,zero_mul,add_zero,sq] at hr
  exact h ⟨r,hr.symm⟩

abbrev k (p : ℕ) := QuadraticAlgebra (ZMod p) 3 0

def dmod (p : ℕ) : Side → k p
  | .J => ⟨2,1⟩
  | .B => ⟨-3,2⟩

theorem inert {p : ℕ} [Fact p.Prime] (a : Side) (h3 : ¬IsSquare (3 : ZMod p))
    (hd : ¬IsSquare ((1+4*dmod p a).norm)) :
    Prime (p : O a) := by
  let _ : Fact (¬IsSquare (3 : ZMod p)) := ⟨h3⟩
  let _ : Fact (∀ r : k p, r^2 ≠ dmod p a + 1*r) := by
    refine ⟨fun r h => ?_⟩
    have he : (2*r-1)^2 = 1+4*dmod p a := by linear_combination 4*h
    exact hd ⟨(2*r-1).norm,by rw [← he,map_pow,sq]⟩
  let _ : Finite (k p) := Finite.of_equiv _ (QuadraticAlgebra.equivProd _ _).symm
  let L := QuadraticAlgebra (k p) (dmod p a) 1
  let _ : Finite L := Finite.of_equiv _ (QuadraticAlgebra.equivProd _ _).symm
  have hn : ((↑(p : O a) : K a)).norm.norm = (((p : ℤ)^4) : ℚ) := by
    rw [← norm,Algebra.coe_norm_int]
    change Algebra.norm ℚ (p : K a) = _
    rw [Algebra.norm_natCast,degree]
    norm_cast
  apply from_field (L := L) hn
  · rw [qcard,qcard,Nat.card_eq_fintype_card,ZMod.card,← pow_mul]
    simp
  intro h
  let R := O a ⧸ ideal (p : O a)
  let f := Ideal.Quotient.mk (ideal (p : O a))
  have hz : (p : R) = 0 := by
    rw [← map_natCast f]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr dvd_rfl)
  let _ : CharP R p := (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr hz
  let _ : Algebra (ZMod p) R := (ZMod.castHom (dvd_refl p) R).toAlgebra
  have hs : f (s a) * f (s a) = (3 : ZMod p) • (1:R) + (0 : ZMod p) • f (s a) := by
    rw [← map_mul,← sq,s_sq]
    simp [Algebra.smul_def,map_ofNat]
  let φ : k p →ₐ[ZMod p] R := QuadraticAlgebra.lift ⟨f (s a),hs⟩
  let _ : Algebra (k p) R := φ.toRingHom.toAlgebra
  have he : f (z a) * f (z a) = dmod p a • (1:R) + (1 : k p) • f (z a) := by
    rw [Algebra.smul_def,mul_one,one_smul,← map_mul,← sq]
    change f _ = φ (dmod p a) + f _
    have hm : φ (dmod p a) = (dmod p a).re • (1:R) + (dmod p a).im • f (s a) := rfl
    rw [hm]
    cases a <;> simp [dmod,z_sq_J,z_sq_B,Algebra.smul_def,map_ofNat] <;> ring
  exact (QuadraticAlgebra.lift ⟨f (z a),he⟩).toRingHom

end
end Seven.Descent.Global
