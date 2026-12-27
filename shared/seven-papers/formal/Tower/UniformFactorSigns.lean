import Tower.UniformLocalNorm
import Tower.UniformPadicSign

namespace Seven.Tower.Uniform
open Seven.Descent Seven.Descent.Global Seven.Tower.SignAction
noncomputable section

variable {a : Side} (v : Place a) {π : v.Ring} (hπ : Irreducible π)

def factorUnit : Class a →* Sign :=
  (MonoidHom.snd _ _).comp (localizationCoordinates v hπ)

open Classical in
lemma factorUnit_residue (x : O a) (hx : ¬v.g ∣ x) :
    factorUnit v hπ (image x) = tok (decide (¬ Global.SquareAt (ideal v.g) x)) := by
  exact congrArg Prod.snd (coordinate_unit v hπ x hx)

lemma factor_coordinates : localizationCoordinates v hπ = (ordChar v.prime).prod (factorUnit v hπ) := by
  exact MonoidHom.ext (fun y => Prod.ext (coordinate_val v hπ y) rfl)

section Norm
variable (p : ℕ) [Fact p.Prime]

def padicUnit : Sq ℚ_[p] →* Sign :=
  (MonoidHom.snd _ _).comp (squareCoordinates (K := ℚ_[p]) PadicInt.irreducible_p
    (reductionSign (PadicInt.toZMod : ℤ_[p] →+* ZMod p)))

local instance : Field (residueField v) :=
  let _ := maximal v.prime
  Ideal.Quotient.field _

local instance : Finite (residueField v) :=
  Ring.HasFiniteQuotients.finiteQuotient (mt Ideal.span_singleton_eq_bot.mp v.prime.ne_zero)

variable [Algebra ℚ_[p] v.L] [Algebra ℤ_[p] v.Ring] [Algebra (ZMod p) (residueField v)]

theorem factor_norm_sign (oddF : ringChar (ZMod p) ≠ 2) (oddE : ringChar (residueField v) ≠ 2)
    (uniformizer : Algebra.norm ℚ_[p] (algebraMap v.Ring v.L π) =
      (p:ℚ_[p])^Module.finrank ℚ_[p] v.L)
    (integral : ∀ u : v.Ringˣ, Algebra.norm ℚ_[p] (algebraMap v.Ring v.L u.val) =
      algebraMap ℤ_[p] ℚ_[p] ((Algebra.norm ℤ_[p]) u.val))
    (reduce : ∀ u : v.Ringˣ, PadicInt.toZMod ((Algebra.norm ℤ_[p]) u.val) =
      (Algebra.norm (ZMod p)) (reductionMap v u.val)) (x : Class a) :
    factorUnit v hπ x = padicUnit p (localSquareNorm (K := ℚ_[p]) (sqMap v.embed x)) :=
  (normalized_norm_sign PadicInt.toZMod (reductionMap v) PadicInt.irreducible_p hπ
    oddF oddE uniformizer integral reduce (sqMap v.embed x)).symm

end Norm

section Product
variable (p : ℕ) [Fact p.Prime]
variable {v w : Place a} {t : v.Ring} {z : w.Ring} (ht : Irreducible t) (hz : Irreducible z)
  [Algebra ℚ_[p] v.L] [Algebra ℚ_[p] w.L]

theorem inert_norm_from_local
    (factor : ∀ x, factorUnit v ht x = padicUnit p (localSquareNorm (sqMap v.embed x)))
    (baseChange : ∀ x, localSquareNorm (sqMap v.embed x) = sqMap (Rat.castHom ℚ_[p]) (normMap a x))
    (x : Class a) : factorUnit v ht x = rationalUnitSign p (normMap a x) := by
  rw [factor,baseChange]
  rfl

theorem split_norm_from_local
    (left : ∀ x, factorUnit v ht x = padicUnit p (localSquareNorm (sqMap v.embed x)))
    (right : ∀ x, factorUnit w hz x = padicUnit p (localSquareNorm (sqMap w.embed x)))
    (baseChange : ∀ x, localSquareNorm (sqMap v.embed x) * localSquareNorm (sqMap w.embed x) =
      sqMap (Rat.castHom ℚ_[p]) (normMap a x)) (x : Class a) :
    factorUnit v ht x * factorUnit w hz x = rationalUnitSign p (normMap a x) := by
  rw [left,right,← map_mul,baseChange]
  rfl

end Product

#print axioms factorUnit_residue
#print axioms split_norm_from_local
end
end Seven.Tower.Uniform
