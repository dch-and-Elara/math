import Tower.UniformOldPacket
import Mathlib.NumberTheory.Padics.RingHoms

namespace Seven.Tower.Uniform
open Seven.Descent Seven.Descent.Global
noncomputable section

variable {a : Side} (v : Place a) (p : ℕ) [Fact p.Prime]
variable (aboveP : v.g ∣ (p : O a))

omit [Fact p.Prime] in
lemma scalar_quotient_dvd (aboveP : v.g ∣ (p : O a)) (n : ℕ) :
    ringChar (O a ⧸ (ideal v.g)^n) ∣ p^n := by
  apply ringChar.dvd
  rw [Nat.cast_pow, ← map_natCast (Ideal.Quotient.mk ((ideal v.g)^n)), ← map_pow]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.pow_mem_pow (Ideal.mem_span_singleton.mpr aboveP) _)

def scalarIntegers : ℤ_[p] →+* v.Ring :=
  AdicCompletion.liftRingHom (ideal v.g)
    (fun n => (ZMod.castHom (scalar_quotient_dvd v p aboveP n) _).comp (PadicInt.toZModPow n))
    (by
      intro m n hm
      have compat := @PadicInt.zmod_cast_comp_toZModPow p _ m n hm
      rw [← compat, ← RingHom.comp_assoc, ← RingHom.comp_assoc]
      exact congrArg (fun f : ZMod (p^n) →+* O a ⧸ (ideal v.g)^m => f.comp (PadicInt.toZModPow n))
        (Subsingleton.elim _ _))

lemma scalar_injective : Function.Injective ((algebraMap v.Ring v.L).comp (scalarIntegers v p aboveP)) := by
  let j := (algebraMap v.Ring v.L).comp (scalarIntegers v p aboveP)
  apply (RingHom.injective_iff_ker_eq_bot j).mpr
  apply le_antisymm _ bot_le
  intro x hx
  change j x = 0 at hx
  change x = 0
  by_contra nz
  let _ : CharZero v.L := charZero_of_injective_ringHom v.embed.injective
  have hp : (p:v.L) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  obtain ⟨m,hm⟩ := IsDiscreteValuationRing.associated_pow_irreducible
    (R := ℤ_[p]) nz PadicInt.irreducible_p
  obtain ⟨w,hw⟩ := hm
  have e := congrArg j hw
  rw [map_mul,hx,zero_mul,map_pow,map_natCast] at e
  exact (pow_ne_zero _ hp) e.symm

def scalarCompletion : ℚ_[p] →+* v.L :=
  IsFractionRing.lift (scalar_injective v p aboveP)

omit [Fact p.Prime] in
lemma completion_prime_mem (aboveP : v.g ∣ (p : O a)) : (p:v.Ring) ∈ completionIdeal v := by
  have h := Ideal.mem_map_of_mem (intoRing v) (Ideal.mem_span_singleton.mpr aboveP)
  simpa only [map_natCast] using h

def scalarResidue : ZMod p →+* (v.Ring ⧸ completionIdeal v) := by
  have eq : (p : v.Ring ⧸ completionIdeal v) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk (completionIdeal v))]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (completion_prime_mem v p aboveP)
  exact ZMod.castHom (ringChar.dvd eq) _

lemma scalarResidue_commutes : (Ideal.Quotient.mk (completionIdeal v)).comp (scalarIntegers v p aboveP) =
    (scalarResidue v p aboveP).comp PadicInt.toZMod := by
  let j := (Ideal.Quotient.mk (completionIdeal v)).comp (scalarIntegers v p aboveP)
  let e := scalarResidue v p aboveP
  apply RingHom.ext
  intro x
  let r := (PadicInt.toZMod x : ZMod p).val
  have hx : (p:ℤ_[p]) ∣ x - (r:ℤ_[p]) := by
    rw [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p,← PadicInt.ker_toZMod,
      RingHom.mem_ker,map_sub,map_natCast]
    exact sub_eq_zero.mpr (ZMod.natCast_zmod_val (PadicInt.toZMod x)).symm
  have jp : j (p:ℤ_[p]) = 0 := by
    change Ideal.Quotient.mk (completionIdeal v) ((scalarIntegers v p aboveP) (p:ℤ_[p])) = 0
    rw [map_natCast]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (completion_prime_mem v p aboveP)
  obtain ⟨t,ht⟩ := hx
  have jx : j x = j (r:ℤ_[p]) := by
    apply sub_eq_zero.mp
    rw [← map_sub,ht,map_mul,jp,zero_mul]
  change j x = e (PadicInt.toZMod x)
  rw [jx,map_natCast,← ZMod.natCast_zmod_val (PadicInt.toZMod x),map_natCast]

def scalarEmbeddings (a : Side) : ScalarEmbeddings a := fun l w =>
  scalarCompletion w.val l.val
    ((packets a ((valid_oldPlaces true true).subset _ (by
      have h := l.property
      simp only [squarePairPlaces,oldPlaces,ite_true,List.mem_append,List.mem_cons,
        List.not_mem_nil,or_false] at h ⊢
      tauto))).all _ w.property).2

#print axioms scalarEmbeddings
end
end Seven.Tower.Uniform
