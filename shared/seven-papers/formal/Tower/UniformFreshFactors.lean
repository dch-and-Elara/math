import Tower.UniformFactorSigns
import Tower.UniformScalarCompletion
import Tower.UniformTraceTransport
import Mathlib.LinearAlgebra.Charpoly.BaseChange
import Mathlib.LinearAlgebra.Determinant

namespace Seven.Tower.Uniform
open Seven.Descent Seven.Descent.Global Seven.Tower.FixedField
open scoped TensorProduct
noncomputable section

structure FreshFactor (a : Side) (p : ℕ) where
  place : Place a
  divides : place.g ∣ (p : O a)
  uniformizer : Irreducible (p : place.Ring)

namespace FreshFactor
variable {a : Side} {p : ℕ} (Q : FreshFactor a p)

abbrev k := residueField Q.place

local instance : Field Q.k :=
  let _ := maximal Q.place.prime
  Ideal.Quotient.field _

local instance : Finite Q.k :=
  Ring.HasFiniteQuotients.finiteQuotient (mt Ideal.span_singleton_eq_bot.mp Q.place.prime.ne_zero)

variable [Fact p.Prime]

abbrev fieldAlgebra : Algebra ℚ_[p] Q.place.L := (scalarCompletion Q.place p Q.divides).toAlgebra
abbrev integerAlgebra : Algebra ℤ_[p] Q.place.Ring := (scalarIntegers Q.place p Q.divides).toAlgebra
abbrev residueAlgebra : Algebra (ZMod p) Q.k :=
  ((completionResidueEquiv Q.place).toRingHom.comp (scalarResidue Q.place p Q.divides)).toAlgebra

lemma residue_char : ringChar Q.k = p := by
  have h : (p : Q.k) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk (ideal Q.place.g))]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr Q.divides)
  let _ : CharP Q.k p := (CharP.charP_iff_prime_eq_zero Fact.out).mpr h
  exact ringChar.eq Q.k p

lemma odd (hp : p ≠ 2) : (2 : O a) ∉ ideal Q.place.g := by
  intro h
  have hz := Ideal.Quotient.eq_zero_iff_mem.mpr h
  rw [map_ofNat] at hz
  exact hp ((Nat.dvd_prime Nat.prime_two).mp
    (Q.residue_char ▸ ringChar.dvd (show (↑(2:ℕ) : Q.k) = 0 from hz)) |>.resolve_left (Fact.out : p.Prime).ne_one)

def coordEquiv (hp : p ≠ 2) : Sq Q.place.L ≃* Coord :=
  completionCoordinates Q.place (Q.odd hp) Q.uniformizer

def restrict : Class a →* Coord := localizationCoordinates Q.place Q.uniformizer

def sign : Class a →* Sign := factorUnit Q.place Q.uniformizer

lemma restrict_eq (hp : p ≠ 2) : Q.restrict = (Q.coordEquiv hp).toMonoidHom.comp (sqMap Q.place.embed) := rfl

local instance : Algebra ℚ_[p] Q.place.L := Q.fieldAlgebra
local instance : Algebra ℤ_[p] Q.place.Ring := Q.integerAlgebra
local instance : Algebra (ZMod p) Q.k := Q.residueAlgebra

theorem scalar_fraction (x : ℤ_[p]) :
    algebraMap Q.place.Ring Q.place.L (algebraMap ℤ_[p] Q.place.Ring x) =
      algebraMap ℚ_[p] Q.place.L (algebraMap ℤ_[p] ℚ_[p] x) :=
  (IsFractionRing.lift_algebraMap (scalar_injective Q.place p Q.divides) x).symm

theorem scalar_reduction (x : ℤ_[p]) :
    reductionMap Q.place (algebraMap ℤ_[p] Q.place.Ring x) =
      algebraMap (ZMod p) Q.k (PadicInt.toZMod x) := by
  have comm := RingHom.congr_fun (scalarResidue_commutes Q.place p Q.divides) x
  have e := congrArg (completionResidueEquiv Q.place) comm
  change completionResidueEquiv Q.place (Ideal.Quotient.mk (completionIdeal Q.place)
    (algebraMap ℤ_[p] Q.place.Ring x)) = _ at e
  change reductionMap Q.place (algebraMap ℤ_[p] Q.place.Ring x) =
    completionResidueEquiv Q.place ((scalarResidue Q.place p Q.divides) (PadicInt.toZMod x))
  simpa only [completionResidueEquiv,RingEquiv.trans_apply,Ideal.quotEquivOfEq_mk,
    RingHom.quotientKerEquivOfSurjective_apply_mk,RingHom.comp_apply] using e

/-- Norm compatibility for an unramified finite extension with common
uniformizer p. The two equalities concern determinants over the
integer rings and residue fields. -/
structure NormData (degree : ℕ) : Prop where
  rank : Module.finrank ℚ_[p] Q.place.L = degree
  integral : ∀ u : Q.place.Ringˣ, Algebra.norm ℚ_[p] (algebraMap Q.place.Ring Q.place.L u.val) =
    algebraMap ℤ_[p] ℚ_[p] (Algebra.norm ℤ_[p] u.val)
  reduction : ∀ u : Q.place.Ringˣ, PadicInt.toZMod (Algebra.norm ℤ_[p] u.val) =
    Algebra.norm (ZMod p) (reductionMap Q.place u.val)

def norm : Q.place.L →* ℚ_[p] := Algebra.norm ℚ_[p]

def squareNorm : Sq Q.place.L →* Sq ℚ_[p] := localSquareNorm (K := ℚ_[p])

lemma squareNorm_cl (x : Q.place.L) (hx : x ≠ 0) : Q.squareNorm (cl x) = cl (Q.norm x) := by
  let u := Units.mk0 x hx
  change Q.squareNorm (cl u.val) = cl (Units.map Q.norm u).val
  rw [cl_unit,cl_unit]
  rfl

theorem sign_norm {degree : ℕ} (N : Q.NormData degree) (oddP : p ≠ 2) (x : Class a) :
    Q.sign x = padicUnit p (Q.squareNorm (sqMap Q.place.embed x)) := by
  have oF : ringChar (ZMod p) ≠ 2 := (ringChar.eq (ZMod p) p).symm ▸ oddP
  have oE : ringChar Q.k ≠ 2 := Q.residue_char.symm ▸ oddP
  apply factor_norm_sign Q.place Q.uniformizer p oF oE _ N.integral N.reduction
  rw [map_natCast,Algebra.norm_natCast]

theorem sign_rational {degree : ℕ} (N : Q.NormData degree) (oddP : p ≠ 2)
    (even : Even degree) (q : ℕ) (hq : q ≠ 0) : Q.sign (rat a q) = 1 := by
  have nz : (q : Q.place.L) ≠ 0 := by
    have := charZero_of_injective_ringHom Q.place.embed.injective
    exact Nat.cast_ne_zero.mpr hq
  rw [Q.sign_norm N oddP]
  change padicUnit p (Q.squareNorm (sqMap Q.place.embed (cl (q : K a)))) = 1
  rw [sqMap_cl,map_natCast,Q.squareNorm_cl _ nz]
  change padicUnit p (cl (Algebra.norm ℚ_[p] (q : Q.place.L))) = 1
  rw [Algebra.norm_natCast,N.rank]
  have square : IsSquare ((q : ℚ_[p])^degree) := by
    obtain ⟨k,rfl⟩ := even
    exact ⟨(q:ℚ_[p])^k,pow_add _ _ _⟩
  rw [(cl_eq _).mpr square,map_one]

end FreshFactor

variable {B : Built} (F : FullPrimeFamily B) {p : ℕ} (hp : F.family.D.good p)

def inertFactor : FreshFactor .J p where
  place := ⟨p,F.family.inert p hp⟩
  divides := dvd_refl _
  uniformizer := by simpa only [map_natCast] using completionGenerator ⟨p,F.family.inert p hp⟩

def markedFactor : FreshFactor .B p where
  place := markedCompletionPlace F hp
  divides := (F.family.split p hp).left_dvd
  uniformizer := by simpa only [map_natCast] using
    localUniformizer (markedCompletionPlace F hp) p _ (F.family.split p hp).eqn (F.family.split p hp).diff

def otherFactor : FreshFactor .B p where
  place := ⟨(F.family.split p hp).mate,(F.family.split p hp).right⟩
  divides := (F.family.split p hp).right_dvd
  uniformizer := by
    let s := F.family.split p hp
    simpa only [map_natCast] using localUniformizer ⟨s.mate,s.right⟩ p (F.family.gen p)
      (s.eqn.trans (mul_comm _ _)) s.rev

include F hp in
lemma good_odd : p ≠ 2 := by have := F.family.prime_large hp; omega

lemma inert_factor_card : Nat.card (inertFactor F hp).k = p^4 := by
  rw [FreshFactor.k,residueField,cardinal]
  change (Algebra.norm ℤ (p : O .J)).natAbs = _
  have e : Algebra.norm ℤ (p : O .J) = (p:ℤ)^4 := by
    apply Int.cast_injective (α := ℚ)
    rw [Algebra.coe_norm_int,Int.cast_pow,Int.cast_natCast]
    change Algebra.norm ℚ (algebraMap (O .J) (K .J) (p:O .J)) = _
    rw [map_natCast,Algebra.norm_natCast,degree]
  rw [e,← Nat.cast_pow,Int.natAbs_natCast]

lemma marked_factor_card : Nat.card (markedFactor F hp).k = p^2 := by
  exact (Nat.card_congr (completionResidueEquiv (markedCompletionPlace F hp)).toEquiv).symm.trans
    (marked_completion_residue_card F hp)

lemma other_factor_card : Nat.card (otherFactor F hp).k = p^2 := by
  rw [FreshFactor.k,residueField,cardinal]
  let s := F.family.split p hp
  change (Algebra.norm ℤ s.mate).natAbs = _
  have e : Algebra.norm ℤ s.mate = (p:ℤ)^2 := by
    let _ : Fact p.Prime := ⟨F.family.D.prime p hp⟩
    apply Int.cast_injective (α := ℚ)
    rw [Algebra.coe_norm_int,Int.cast_pow,Int.cast_natCast]
    exact mate_norm (F.family.D.prime p hp) s.eqn (F.family.arithmetic p hp).2.1
  rw [e,← Nat.cast_pow,Int.natAbs_natCast]

lemma inert_primes_above (I : Ideal (O .J)) (prime : I.IsPrime) (mem : (p:O .J) ∈ I) :
    I = ideal (inertFactor F hp).place.g := by
  have lower : ideal (inertFactor F hp).place.g ≤ I := (Ideal.span_singleton_le_iff_mem _).mpr mem
  exact ((maximal (inertFactor F hp).place.prime).eq_of_le prime.ne_top lower).symm

lemma split_primes_above (I : Ideal (O .B)) (prime : I.IsPrime) (mem : (p:O .B) ∈ I) :
    I = ideal (markedFactor F hp).place.g ∨ I = ideal (otherFactor F hp).place.g := by
  let s := F.family.split p hp
  rw [s.eqn] at mem
  rcases prime.mem_or_mem mem with left|right
  · have lower : ideal (markedFactor F hp).place.g ≤ I := (Ideal.span_singleton_le_iff_mem _).mpr left
    exact .inl ((maximal (markedFactor F hp).place.prime).eq_of_le prime.ne_top lower).symm
  · have lower : ideal (otherFactor F hp).place.g ≤ I := (Ideal.span_singleton_le_iff_mem _).mpr right
    exact .inr ((maximal (otherFactor F hp).place.prime).eq_of_le prime.ne_top lower).symm

lemma split_primes_distinct : ideal (markedFactor F hp).place.g ≠ ideal (otherFactor F hp).place.g := by
  intro h
  exact (F.family.split p hp).diff (Ideal.span_singleton_eq_span_singleton.mp h).dvd

section Determinant
variable {R S A D E : Type*} [CommRing R] [CommRing S] [CommRing A] [Algebra R A]
  [Algebra R S] [Module.Free R S] [Module.Finite R S]

theorem tensor_norm (x : S) :
    Algebra.norm A ((1:A) ⊗ₜ[R] x) = algebraMap R A (Algebra.norm R x) := by
  rw [Algebra.norm_apply,Algebra.norm_apply,← Algebra.baseChange_lmul,LinearMap.det_baseChange]

variable [CommRing D] [CommRing E] [Algebra A D] [Algebra A E]
  [Module.Free A D] [Module.Free A E] [Module.Finite A D] [Module.Finite A E]

theorem factor_prod_norm (x : D × E) : Algebra.norm A x = Algebra.norm A x.1 * Algebra.norm A x.2 := by
  simp only [Algebra.norm_apply]
  have e : (Algebra.lmul A (D × E) x : D × E →ₗ[A] D × E) =
      (Algebra.lmul A D x.1).prodMap (Algebra.lmul A E x.2) := by ext <;> rfl
  rw [e,LinearMap.det_prodMap]

end Determinant

#print axioms FreshFactor.sign_rational
#print axioms tensor_norm
#print axioms factor_prod_norm
end
end Seven.Tower.Uniform
