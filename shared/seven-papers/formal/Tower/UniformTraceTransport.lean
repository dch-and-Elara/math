import Tower.UniformLocalGeometry
import Tower.UniformDVR
import Tower.NormFuture
import Mathlib.NumberTheory.Padics.RingHoms
import Tower.UniformScalarCompletion
import Tower.UniformCompletionRows

namespace Seven.Tower.Uniform
open Polynomial
noncomputable section
set_option linter.unusedSectionVars false

lemma trace_bit_unique (U : Subgroup SplitCoord) (l k : Bool)
    (bound : Nat.card U ≤ 4) (branch : branchCoord ∈ U)
    (old : traceCoord l ∈ U) (new : traceCoord k ∈ U) : l = k := by
  have h := (split_membership U l bound branch old false true k k).mp new
  exact (congrArg Prod.fst h).symm

namespace OddCoordinates
variable {R : Type*} [CommRing R] [IsDomain R] {I : Ideal R} [I.IsMaximal] [HenselianRing R I]
  {π : R} (C : OddCoordinates I π) (σ : R ≃+* R) (r c s : R)

lemma scaled_branch {z t : R}
    (hz : residueUnit I (-s*z)) (ht : residueUnit I t) :
    C.value (-(π*(s*t^2))*z) = C.value (-(π*s)*z) := by
  rw [show -(π*(s*t^2))*z = π*((-s*z)*(t*t)) by ring,
    show -(π*s)*z = π*(-s*z) by ring,
    C.once _ (unit_mul hz (unit_mul ht ht)),C.once _ hz,
    C.mul _ _ hz (unit_mul ht ht),C.mul _ _ ht ht,sign_sq,mul_one]

/-- A rational unit square in the common unramified quadratic field
rescales the ordinate. The conjugate pair, with unchanged abscissa,
has the same norm column in both Kummer images. -/
theorem common_trace {t : R} (ht : residueUnit I t)
    (U V : Subgroup SplitCoord) (E : C.SplitEvaluation σ r c s U)
    (E' : C.SplitEvaluation σ r c (s*t^2) V)
    (hπ : π ∈ I) (hnπ : π ≠ 0) (h2 : (2 : R) ∉ I)
    (simple : residueUnit I (s*r*(r-σ r)*(otherQuad σ c).eval r))
    (hr : residueUnit I (-s*r)) (hc : residueUnit I (-s*c))
    (invol : ∀ x, σ (σ x) = x)
    (stable : ∀ x, residueUnit I x → residueUnit I (σ x))
    (invariant : ∀ x, C.sign (σ x) = C.sign x)
    (ss : C.sign s = 1) (sr : C.sign r = 1) :
    ∃ l, traceCoord l ∈ U ∧ traceCoord l ∈ V := by
  have Eboth : C.SplitEvaluation σ r c s (U ⊓ V) := by
    constructor
    · refine ⟨E.branch,?_⟩
      have h := E'.branch
      rw [C.scaled_branch s hr ht,C.scaled_branch s hc ht] at h
      exact h
    · intro x y eq hx hy hr hr' hc hc'
      refine ⟨E.point x y eq hx hy hr hr' hc hc',E'.point x (y*t) ?_
        hx (mul_ne_zero hy (fun h => ht (by rw [h,map_zero]))) hr hr' hc hc'⟩
      rw [mul_pow,eq]
      unfold ramifiedRhs
      ring
  exact C.trace_in σ r c s (U ⊓ V) Eboth hπ hnπ h2 simple invol stable invariant ss sr

theorem diagonal_stable {t : R} (ht : residueUnit I t)
    (U V : Subgroup SplitCoord) (E : C.SplitEvaluation σ r c s U)
    (E' : C.SplitEvaluation σ r c (s*t^2) V)
    (hπ : π ∈ I) (hnπ : π ≠ 0) (h2 : (2 : R) ∉ I)
    (simple : residueUnit I (s*r*(r-σ r)*(otherQuad σ c).eval r))
    (hr : residueUnit I (-s*r)) (hc : residueUnit I (-s*c))
    (invol : ∀ x, σ (σ x) = x)
    (stable : ∀ x, residueUnit I x → residueUnit I (σ x))
    (invariant : ∀ x, C.sign (σ x) = C.sign x)
    (ss : C.sign s = 1) (sr : C.sign r = 1)
    (uc : Nat.card U ≤ 4) (vc : Nat.card V ≤ 4)
    (wu : branchCoord ∈ U) (wv : branchCoord ∈ V)
    {i j : Bool} (tu : traceCoord i ∈ U) (tv : traceCoord j ∈ V) :
    i = j := by
  obtain ⟨l,hu,hv⟩ := C.common_trace σ r c s ht U V E E' hπ hnπ h2 simple hr hc invol stable invariant ss sr
  exact (trace_bit_unique U i l uc wu tu hu).trans (trace_bit_unique V l j vc wv hv tv)

end OddCoordinates

section RationalUnit
open IsLocalRing Seven.Descent

variable {R : Type} [CommRing R] [IsDomain R] [IsLocalRing R]
  {I : Ideal R} [I.IsMaximal] [HenselianRing R I]
  {p : ℕ} [Fact p.Prime] (odd : Odd p)
  (inc : ℤ_[p] →+* R) (res : ZMod p →+* R ⧸ I)
  (card : Nat.card (R ⧸ I) = p^2)
  (compat : (Ideal.Quotient.mk I).comp inc = res.comp PadicInt.toZMod)

include odd card compat in
theorem quadratic_unit_lift (h2 : (2:R) ∉ I) (u : ℤ_[p]ˣ) :
    ∃ t : R, residueUnit I t ∧ inc u.val = t^2 := by
  let _ := Ideal.Quotient.field I
  let q := Ideal.Quotient.mk I
  have hsq : IsSquare (q (inc u.val)) := by
    change IsSquare (((Ideal.Quotient.mk I).comp inc) u.val)
    rw [compat]
    exact Norm.quadratic_square odd res card (PadicInt.toZMod u.val)
  have hunit : q (inc u.val) ≠ 0 := (u.isUnit.map (q.comp inc)).ne_zero
  obtain ⟨r,hr⟩ := hsq
  obtain ⟨w,hw⟩ := Ideal.Quotient.mk_surjective r
  have wunit : IsUnit w := by
    by_contra h
    have hI : w ∈ I := (IsLocalRing.eq_maximalIdeal (inferInstance : I.IsMaximal)).symm ▸
      (show w ∈ maximalIdeal R from h)
    exact hunit (by rw [hr,← hw,Ideal.Quotient.eq_zero_iff_mem.mpr hI,zero_mul])
  have two : IsUnit (2:R) := by
    by_contra h
    exact h2 ((IsLocalRing.eq_maximalIdeal (inferInstance : I.IsMaximal)).symm ▸
      (show (2:R) ∈ maximalIdeal R from h))
  obtain ⟨t,ht⟩ := square_of_unit_derivative (I:=I) (two.mul wunit) (u := inc u.val) (y := w)
    (Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_sub,map_pow,hw,hr,sq,sub_self]))
  have eq : inc u.val = t^2 := by simpa only [sq] using ht
  exact ⟨t,fun e => hunit (by rw [eq,map_pow,e,zero_pow (by decide)]),eq⟩

include odd card compat in
theorem OddCoordinates.rational_twist_diagonal {π : R} (C : OddCoordinates I π)
    (σ : R ≃+* R) (r c s : R) (u : ℤ_[p]ˣ) (U V : Subgroup SplitCoord)
    (E : C.SplitEvaluation σ r c s U) (E' : C.SplitEvaluation σ r c (s*inc u.val) V)
    (hπ : π ∈ I) (hnπ : π ≠ 0) (h2 : (2 : R) ∉ I)
    (simple : residueUnit I (s*r*(r-σ r)*(otherQuad σ c).eval r))
    (hr : residueUnit I (-s*r)) (hc : residueUnit I (-s*c))
    (invol : ∀ x, σ (σ x) = x) (stable : ∀ x, residueUnit I x → residueUnit I (σ x))
    (invariant : ∀ x, C.sign (σ x) = C.sign x) (ss : C.sign s = 1) (sr : C.sign r = 1)
    (uc : Nat.card U ≤ 4) (vc : Nat.card V ≤ 4)
    (wu : branchCoord ∈ U) (wv : branchCoord ∈ V)
    {i j : Bool} (tu : traceCoord i ∈ U) (tv : traceCoord j ∈ V)
    (generatorBit : Bool) : (generatorBit ^^ i) = (generatorBit ^^ j) := by
  obtain ⟨t,ht,eq⟩ := quadratic_unit_lift odd inc res card compat h2 u
  rw [eq] at E'
  exact congrArg (generatorBit ^^ ·) (C.diagonal_stable σ r c s ht U V E E' hπ hnπ h2 simple
    hr hc invol stable invariant ss sr uc vc wu wv tu tv)

end RationalUnit

section ActualCompletion
open Seven.Descent Seven.Descent.Global Seven.Tower.FixedField

def completionResidueEquiv {a : Side} (v : Place a) :
    (v.Ring ⧸ completionIdeal v) ≃+* residueField v :=
  (Ideal.quotEquivOfEq (completionReduction_ker v).symm).trans
    (RingHom.quotientKerEquivOfSurjective (completionReduction_surjective v))

variable {B : Built} (F : FullPrimeFamily B) {p : ℕ} (hp : F.family.D.good p)

def markedCompletionPlace : Place .B := ⟨F.family.gen p,(F.family.split p hp).left⟩

theorem marked_completion_residue_card :
    Nat.card ((markedCompletionPlace F hp).Ring ⧸ completionIdeal (markedCompletionPlace F hp)) = p^2 := by
  rw [Nat.card_congr (completionResidueEquiv (markedCompletionPlace F hp)).toEquiv,cardinal]
  change (Algebra.norm ℤ (F.family.gen p)).natAbs = _
  have eq : Algebra.norm ℤ (F.family.gen p) = (p:ℤ)^2 := by
    apply Int.cast_injective (α := ℚ)
    rw [Algebra.coe_norm_int,Int.cast_pow,Int.cast_natCast]
    exact (F.family.arithmetic p hp).2.1
  rw [eq,← Nat.cast_pow,Int.natAbs_natCast]

theorem marked_completion_unit_square :
    let v := markedCompletionPlace F hp
    letI : Fact p.Prime := ⟨F.family.D.prime p hp⟩
    ∀ u : ℤ_[p]ˣ,
    ∃ t : v.Ring, residueUnit (completionIdeal v) t ∧
      scalarIntegers v p (F.family.split p hp).left_dvd u.val = t^2 := by
  dsimp only
  intro u
  let v := markedCompletionPlace F hp
  let _ : Fact p.Prime := ⟨F.family.D.prime p hp⟩
  let _ : (completionIdeal v).IsMaximal := completionIdeal_maximal v
  let _ := AdicCompletion.isAdicComplete_self (ideal v.g) (ideal v.g).fg_of_isNoetherianRing
  let _ := isLocalRing_of_isAdicComplete_maximal (completionIdeal v)
  let _ := Ideal.Quotient.field (completionIdeal v)
  let dp : v.g ∣ (p:O .B) := (F.family.split p hp).left_dvd
  let e := scalarResidue v p dp
  have n : p ≠ 2 := by have := F.family.prime_large hp; omega
  have odd := (F.family.D.prime p hp).odd_of_ne_two n
  have h2 : (2 : v.Ring) ∉ completionIdeal v := by
    intro hm
    have eq := Ideal.Quotient.eq_zero_iff_mem.mpr hm
    rw [map_ofNat] at eq
    have ez : (2:ZMod p) = 0 := e.injective (by rw [map_ofNat,map_zero,eq])
    have hd := (CharP.cast_eq_zero_iff (ZMod p) p 2).mp ez
    exact (Nat.not_dvd_of_pos_of_lt (by decide) (by have := F.family.prime_large hp; omega)) hd
  exact quadratic_unit_lift odd (scalarIntegers v p dp) e (marked_completion_residue_card F hp)
    (scalarResidue_commutes v p dp) h2 u

end ActualCompletion

#print axioms OddCoordinates.diagonal_stable
#print axioms quadratic_unit_lift
#print axioms OddCoordinates.rational_twist_diagonal
#print axioms marked_completion_unit_square
end
end Seven.Tower.Uniform
