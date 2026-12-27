import Tower.UniformSquareChart
import Tower.UniformLocalGeometry
import Mathlib.FieldTheory.Finite.GaloisField

namespace Seven.Tower.Uniform
open Seven.Descent Seven.Descent.Global
noncomputable section

lemma residue_norm_sign {F E : Type*} [Field F] [Field E] [Finite F] [Finite E]
    [Algebra F E] (oddF : ringChar F ≠ 2) (oddE : ringChar E ≠ 2) (u : Eˣ) :
    residueSign F (Units.map (Algebra.norm F (S := E)) u) = residueSign E u := by
  classical
  let _ := Fintype.ofFinite F
  let _ := Fintype.ofFinite E
  let n := Units.map (Algebra.norm F (S := E)) u
  rw [residueSign_eq,residueSign_eq]
  apply congrArg tok
  apply decide_eq_decide.mpr
  apply not_congr
  change IsSquare n.val ↔ IsSquare u.val
  rw [FiniteField.isSquare_iff oddF n.ne_zero,FiniteField.isSquare_iff oddE u.ne_zero]
  change n.val^(Fintype.card F/2) = 1 ↔ u.val^(Fintype.card E/2) = 1
  have eq := FiniteField.algebraMap_norm_eq_pow (K := F) (K' := E) (x := u.val)
  change algebraMap F E n.val = _ at eq
  rw [← (algebraMap F E).injective.eq_iff,map_pow,map_one,eq,← pow_mul]
  simp only [← Nat.card_eq_fintype_card]
  have d : (Nat.card F - 1) ∣ (Nat.card E - 1) := by
    let _ : Module.Finite F E := Module.Finite.of_finite
    have card : Nat.card E = Nat.card F ^ Module.finrank F E := by
      simpa only [Nat.card_eq_fintype_card] using Module.card_eq_pow_finrank (K := F) (V := E)
    rw [card]
    simpa only [one_pow] using Nat.sub_dvd_pow_sub_pow (Nat.card F) 1 (Module.finrank F E)
  have oF : Nat.card F % 2 = 1 := by
    simpa only [Nat.card_eq_fintype_card] using FiniteField.odd_card_of_char_ne_two oddF
  have oE : Nat.card E % 2 = 1 := by
    simpa only [Nat.card_eq_fintype_card] using FiniteField.odd_card_of_char_ne_two oddE
  have h : ((Nat.card E - 1) / (Nat.card F - 1)) * (Nat.card F/2) = Nat.card E/2 := by
    have e := Nat.div_mul_cancel d
    have e' : Nat.card F - 1 = (Nat.card F / 2)*2 := by omega
    rw [e'] at e ⊢
    rw [← mul_assoc] at e
    omega
  rw [h]

variable {a : Side} (v : Place a)

local instance : Field (residueField v) :=
  let _ := maximal v.prime
  Ideal.Quotient.field _

local instance : Finite (residueField v) :=
  Ring.HasFiniteQuotients.finiteQuotient (mt Ideal.span_singleton_eq_bot.mp v.prime.ne_zero)

lemma completionReduction_surjective : Function.Surjective (reductionMap v) :=
  AdicCompletion.evalOneₐ_surjective (ideal v.g)

lemma completionReduction_ker : RingHom.ker (reductionMap v) = completionIdeal v :=
  AdicCompletion.ker_evalOneₐ_eq_map _ (ideal v.g).fg_of_isNoetherianRing

open Classical in
def completionOddCoordinates {π : v.Ring} (hπ : Irreducible π) :
    OddCoordinates (completionIdeal v) π where
  sign x := tok (decide (¬ IsSquare (reductionMap v x)))
  value x := squareCoordinates hπ (completionSign v) (cl (algebraMap v.Ring v.L x))
  residue x y h := by
    have h' : reductionMap v x = reductionMap v y := by
      apply sub_eq_zero.mp
      rw [← map_sub,← RingHom.mem_ker,completionReduction_ker]
      exact Ideal.Quotient.eq.mp h
    exact congrArg (fun z : residueField v => tok (decide (¬ IsSquare z))) h'
  mul x y hx hy := by
    let ρ := reductionMap v
    have nz {z : v.Ring} (hz : residueUnit (completionIdeal v) z) : ρ z ≠ 0 := by
      intro e
      apply hz
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      rw [← completionReduction_ker v, RingHom.mem_ker]
      exact e
    let u := Units.mk0 (ρ x) (nz hx)
    let w := Units.mk0 (ρ y) (nz hy)
    rw [map_mul]
    change tok (decide (¬ IsSquare (u*w).val)) =
      tok (decide (¬ IsSquare u.val)) * tok (decide (¬ IsSquare w.val))
    rw [← residueSign_eq _ (u*w),← residueSign_eq _ u,← residueSign_eq _ w,map_mul]
  one := by simp
  unit x hx := by
    let _ := completionIdeal_maximal v
    let _ := AdicCompletion.isAdicComplete_self (ideal v.g) (ideal v.g).fg_of_isNoetherianRing
    let _ := isLocalRing_of_isAdicComplete_maximal (completionIdeal v)
    have hu : IsUnit x := by
      by_contra h
      exact hx (Ideal.Quotient.eq_zero_iff_mem.mpr ((IsLocalRing.eq_maximalIdeal
        (completionIdeal_maximal v)).symm ▸ (show x ∈ IsLocalRing.maximalIdeal v.Ring from h)))
    obtain ⟨u,rfl⟩ := hu
    rw [← mul_one (u.val),← pow_zero π,squareCoordinates_apply]
    change (1, completionSign v u) = (1,tok (readBit (tok (decide (¬ IsSquare (reductionMap v (u.val*π^0)))))))
    rw [pow_zero,mul_one,read_tok]
    exact Prod.ext rfl (residueSign_eq _ (Units.map (reductionMap v).toMonoidHom u))
  once x hx := by
    let _ := completionIdeal_maximal v
    let _ := AdicCompletion.isAdicComplete_self (ideal v.g) (ideal v.g).fg_of_isNoetherianRing
    let _ := isLocalRing_of_isAdicComplete_maximal (completionIdeal v)
    have hu : IsUnit x := by
      by_contra h
      exact hx (Ideal.Quotient.eq_zero_iff_mem.mpr ((IsLocalRing.eq_maximalIdeal
        (completionIdeal_maximal v)).symm ▸ (show x ∈ IsLocalRing.maximalIdeal v.Ring from h)))
    obtain ⟨u,rfl⟩ := hu
    have h : π*u.val = u.val*π^1 := by rw [pow_one,mul_comm]
    rw [h,squareCoordinates_apply]
    rw [read_tok]
    exact Prod.ext rfl (residueSign_eq _ (Units.map (reductionMap v).toMonoidHom u))

#print axioms residue_norm_sign
#print axioms completionOddCoordinates
end
end Seven.Tower.Uniform
