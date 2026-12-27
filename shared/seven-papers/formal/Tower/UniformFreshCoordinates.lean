import Tower.UniformFreshFactors
import Tower.PacketCharts

namespace Seven.Tower.Uniform
open Seven.Descent Seven.Descent.Global Seven.Tower.FixedField Seven.Tower.Primes
open Seven.Tower.Curves
open Seven.Tower.SignAction (nonsquare)
open scoped TensorProduct
noncomputable section

section ScalarExtensions
variable {a : Side} {p : ℕ} [Fact p.Prime] (Q : FreshFactor a p)

local instance : Field Q.k :=
  let _ := maximal Q.place.prime
  Ideal.Quotient.field _

local instance : Finite Q.k :=
  Ring.HasFiniteQuotients.finiteQuotient (mt Ideal.span_singleton_eq_bot.mp Q.place.prime.ne_zero)

local instance : Algebra ℚ_[p] Q.place.L := Q.fieldAlgebra
local instance : Algebra ℤ_[p] Q.place.Ring := Q.integerAlgebra
local instance : Algebra (ZMod p) Q.k := Q.residueAlgebra
local instance : Algebra ℤ_[p] (ZMod p) := PadicInt.toZMod.toAlgebra

/-- Scalar extension of the actual unramified integers to the fraction
field and to the residue field, with their universal inclusion maps. -/
structure IntegralExtensions (degree : ℕ) where
  [free : Module.Free ℤ_[p] Q.place.Ring]
  [finite : Module.Finite ℤ_[p] Q.place.Ring]
  card : Nat.card Q.k = p^degree
  fractional : ℚ_[p] ⊗[ℤ_[p]] Q.place.Ring ≃ₐ[ℚ_[p]] Q.place.L
  fractional_value : ∀ x, fractional (1 ⊗ₜ[ℤ_[p]] x) = algebraMap Q.place.Ring Q.place.L x
  residual : ZMod p ⊗[ℤ_[p]] Q.place.Ring ≃ₐ[ZMod p] Q.k
  residual_value : ∀ x, residual (1 ⊗ₜ[ℤ_[p]] x) = reductionMap Q.place x

theorem IntegralExtensions.normData {degree : ℕ} (E : IntegralExtensions Q degree) : Q.NormData degree := by
  let _ := E.free
  let _ := E.finite
  have fractionRank : Module.finrank ℚ_[p] Q.place.L = Module.finrank ℤ_[p] Q.place.Ring :=
    E.fractional.toLinearEquiv.finrank_eq.symm.trans Module.finrank_baseChange
  have residueRank : Module.finrank (ZMod p) Q.k = Module.finrank ℤ_[p] Q.place.Ring :=
    E.residual.toLinearEquiv.finrank_eq.symm.trans Module.finrank_baseChange
  have cardEq : Nat.card Q.k = p ^ Module.finrank (ZMod p) Q.k := by
    classical
    let _ := Fintype.ofFinite Q.k
    rw [Nat.card_eq_fintype_card,Module.card_eq_pow_finrank (K := ZMod p),ZMod.card]
  have degreeEq := Nat.pow_right_injective (Fact.out : p.Prime).one_lt (cardEq.symm.trans E.card)
  refine ⟨(fractionRank.trans residueRank.symm).trans degreeEq,?_,?_⟩
  · intro u
    rw [← E.fractional_value,Algebra.norm_eq_of_algEquiv,tensor_norm]
  · intro u
    change algebraMap ℤ_[p] (ZMod p) (Algebra.norm ℤ_[p] u.val) = Algebra.norm (ZMod p) (reductionMap Q.place u.val)
    rw [← E.residual_value,Algebra.norm_eq_of_algEquiv,tensor_norm]

end ScalarExtensions

section CompletionProduct
variable {a : Side} (p : ℕ) [Fact p.Prime] {L : Type} [CommRing L] [Algebra ℚ_[p] L]

/-- Tensor decomposition, with the restriction of global elements
given by the actual completion embeddings. -/
structure CompletionTensor (value : K a → L) where
  iso : ℚ_[p] ⊗[ℚ] K a ≃ₐ[ℚ_[p]] L
  restrict : ∀ x, iso (1 ⊗ₜ[ℚ] x) = value x

theorem CompletionTensor.norm (value : K a → L) (D : CompletionTensor p value) (x : K a) :
    Algebra.norm ℚ_[p] (value x) = (Algebra.norm ℚ x : ℚ_[p]) := by
  rw [← D.restrict,Algebra.norm_eq_of_algEquiv,tensor_norm]
  rfl

end CompletionProduct

section SquareclassBaseChange
variable {a : Side} {p : ℕ} [Fact p.Prime] (Q R : FreshFactor a p)

local instance : Algebra ℚ_[p] Q.place.L := Q.fieldAlgebra
local instance : Algebra ℚ_[p] R.place.L := R.fieldAlgebra

theorem FreshFactor.squareNorm_inert (D : CompletionTensor p Q.place.embed) (x : Class a) :
    Q.squareNorm (sqMap Q.place.embed x) = sqMap (Rat.castHom ℚ_[p]) (normMap a x) := by
  obtain ⟨u,rfl⟩ := quotient_sq_surjective (K a) x
  rw [← cl_unit]
  have left := (congrArg Q.squareNorm (sqMap_cl Q.place.embed u.val)).trans
    (Q.squareNorm_cl _ ((map_ne_zero_iff Q.place.embed Q.place.embed.injective).mpr u.ne_zero))
  have right := (congrArg (sqMap (Rat.castHom ℚ_[p])) (normMap_cl u.val u.ne_zero)).trans
    (sqMap_cl (Rat.castHom ℚ_[p]) (Algebra.norm ℚ u.val))
  exact left.trans ((congrArg cl (CompletionTensor.norm p Q.place.embed D u.val)).trans right.symm)

theorem FreshFactor.squareNorm_split [FiniteDimensional ℚ_[p] Q.place.L] [FiniteDimensional ℚ_[p] R.place.L]
    (D : CompletionTensor p (fun z : K a => (Q.place.embed z,R.place.embed z))) (x : Class a) :
    Q.squareNorm (sqMap Q.place.embed x) * R.squareNorm (sqMap R.place.embed x) =
      sqMap (Rat.castHom ℚ_[p]) (normMap a x) := by
  obtain ⟨u,rfl⟩ := quotient_sq_surjective (K a) x
  rw [← cl_unit]
  have nzQ := (map_ne_zero_iff Q.place.embed Q.place.embed.injective).mpr u.ne_zero
  have nzR := (map_ne_zero_iff R.place.embed R.place.embed.injective).mpr u.ne_zero
  have nq : Q.norm (Q.place.embed u.val) ≠ 0 := (Units.map Q.norm (Units.mk0 _ nzQ)).ne_zero
  have nr : R.norm (R.place.embed u.val) ≠ 0 := (Units.map R.norm (Units.mk0 _ nzR)).ne_zero
  have left := (congrArg Q.squareNorm (sqMap_cl Q.place.embed u.val)).trans (Q.squareNorm_cl _ nzQ)
  have right := (congrArg R.squareNorm (sqMap_cl R.place.embed u.val)).trans (R.squareNorm_cl _ nzR)
  have result := (congrArg (sqMap (Rat.castHom ℚ_[p])) (normMap_cl u.val u.ne_zero)).trans
    (sqMap_cl (Rat.castHom ℚ_[p]) (Algebra.norm ℚ u.val))
  have eq := (factor_prod_norm (A := ℚ_[p]) (Q.place.embed u.val,R.place.embed u.val)).symm.trans
    (CompletionTensor.norm p (fun z : K a => (Q.place.embed z,R.place.embed z)) D u.val)
  exact (congrArg₂ (· * ·) left right).trans
    ((cl_mul nq nr).symm.trans ((congrArg cl eq).trans result.symm))

end SquareclassBaseChange

section Prime
variable {B : Built} (F : FullPrimeFamily B) {p : ℕ} (hp : F.family.D.good p) [Fact p.Prime]

abbrev inertTensor :=
  let _ := (inertFactor F hp).fieldAlgebra
  CompletionTensor (p := p) (inertFactor F hp).place.embed

abbrev splitTensor :=
  let _ := (markedFactor F hp).fieldAlgebra
  let _ := (otherFactor F hp).fieldAlgebra
  CompletionTensor (p := p) (fun x : K .B => ((markedFactor F hp).place.embed x, (otherFactor F hp).place.embed x))

/-- Scalar extension of the three actual local factors of the two
quartic fields. The degree and restriction maps precede any choice of
Kummer or squareclass coordinates. -/
structure PrimeNorms where
  j : (inertFactor F hp).NormData 4
  marked : (markedFactor F hp).NormData 2
  other : (otherFactor F hp).NormData 2
  inert : inertTensor F hp
  split : splitTensor F hp

def PrimeNorms.ofExtensions (j : IntegralExtensions (inertFactor F hp) 4)
    (marked : IntegralExtensions (markedFactor F hp) 2) (other : IntegralExtensions (otherFactor F hp) 2)
    (inert : inertTensor F hp) (split : splitTensor F hp) : PrimeNorms F hp :=
  ⟨j.normData,marked.normData,other.normData,inert,split⟩

namespace PrimeNorms
variable (N : PrimeNorms F hp)

include N

theorem inert_norm (x : Class .J) :
    (inertFactor F hp).squareNorm (sqMap (inertFactor F hp).place.embed x) =
      sqMap (Rat.castHom ℚ_[p]) (normMap .J x) :=
  (inertFactor F hp).squareNorm_inert N.inert x

theorem split_norm (x : Class .B) :
    (markedFactor F hp).squareNorm (sqMap (markedFactor F hp).place.embed x) *
      (otherFactor F hp).squareNorm (sqMap (otherFactor F hp).place.embed x) =
      sqMap (Rat.castHom ℚ_[p]) (normMap .B x) := by
  let Q := markedFactor F hp
  let R := otherFactor F hp
  let _ := Q.fieldAlgebra
  let _ := R.fieldAlgebra
  have qr : Module.finrank ℚ_[p] Q.place.L = 2 := N.marked.rank
  have rr : Module.finrank ℚ_[p] R.place.L = 2 := N.other.rank
  let _ : FiniteDimensional ℚ_[p] Q.place.L := Module.finite_of_finrank_pos (qr.symm ▸ Nat.zero_lt_two)
  let _ : FiniteDimensional ℚ_[p] R.place.L := Module.finite_of_finrank_pos (rr.symm ▸ Nat.zero_lt_two)
  exact Q.squareNorm_split R N.split x

theorem inert_sign (x : Class .J) : (inertFactor F hp).sign x = atNorm F hp .J x := by
  rw [(inertFactor F hp).sign_norm N.j (good_odd F hp),N.inert_norm]
  rfl

theorem split_sign (x : Class .B) :
    (markedFactor F hp).sign x * (otherFactor F hp).sign x = atNorm F hp .B x := by
  rw [(markedFactor F hp).sign_norm N.marked (good_odd F hp),
    (otherFactor F hp).sign_norm N.other (good_odd F hp),← map_mul,N.split_norm]
  rfl

theorem inert_coordinates : (inertFactor F hp).restrict = (ordChar (F.family.inert p hp)).prod (atNorm F hp .J) := by
  rw [FreshFactor.restrict,factor_coordinates]
  exact congrArg (fun e => (ordChar (F.family.inert p hp)).prod e) (MonoidHom.ext N.inert_sign)

end PrimeNorms

end Prime

def FamilyNorms {B : Built} (F : FullPrimeFamily B) :=
  ∀ p, ∀ hp : F.family.D.good p,
    let _ : Fact p.Prime := ⟨F.family.D.prime p hp⟩
    PrimeNorms F hp

/-- The unramified norm theorem can be supplied once, then applied to
the residue degrees proved for the three factors of this prime family. -/
def UnramifiedNormTheorem : Prop :=
  ∀ {a p} [Fact p.Prime] (Q : FreshFactor a p) (f : ℕ), Nat.card Q.k = p^f → Q.NormData f

def FamilyNorms.ofUnramified {B : Built} (F : FullPrimeFamily B) (U : UnramifiedNormTheorem)
    (inert : ∀ p (hp : F.family.D.good p), let _ : Fact p.Prime := ⟨F.family.D.prime p hp⟩; inertTensor F hp)
    (split : ∀ p (hp : F.family.D.good p), let _ : Fact p.Prime := ⟨F.family.D.prime p hp⟩; splitTensor F hp) :
    FamilyNorms F := by
  intro p hp
  let _ : Fact p.Prime := ⟨F.family.D.prime p hp⟩
  exact ⟨U (inertFactor F hp) 4 (inert_factor_card F hp),U (markedFactor F hp) 2 (marked_factor_card F hp),
    U (otherFactor F hp) 2 (other_factor_card F hp),inert p hp,split p hp⟩

section Batch
variable {B : Built} (F : FullPrimeFamily B)

variable {n : ℕ} (f : Index n → ℕ) (good : ∀ i, F.family.D.good (f i))
  (N : FamilyNorms F)

def batchBCoordinates (i : Index n) : BCoordinates (fun j => F.family.split (f j) (good j)) i where
  unit c := if c then (otherFactor F (good i)).sign else (markedFactor F (good i)).sign
  normUnit := atNorm F (good i) .B
  norm_rule x := by
    let _ : Fact (f i).Prime := ⟨F.family.D.prime _ (good i)⟩
    exact PrimeNorms.split_sign F (good i) (N (f i) (good i)) x
  rat_unit j c := by
    let _ : Fact (f i).Prime := ⟨F.family.D.prime _ (good i)⟩
    have nj := (F.family.D.prime _ (good j)).ne_zero
    cases c
    · exact (markedFactor F (good i)).sign_rational (N (f i) (good i)).marked (good_odd F (good i)) (by decide) _ nj
    · exact (otherFactor F (good i)).sign_rational (N (f i) (good i)).other (good_odd F (good i)) (by decide) _ nj
  norm_gen j := by
    rw [atNorm,MonoidHom.comp_apply,F.family.norm_gen _ (good j),map_one]

theorem batchBCoordinates_map (i : Index n) :
    (batchBCoordinates F f good N i).map = (markedFactor F (good i)).restrict.prod (otherFactor F (good i)).restrict := by
  rw [FreshFactor.restrict,FreshFactor.restrict,factor_coordinates,factor_coordinates]
  rfl

theorem batchBCoordinates_residue (i : Index n) (x : O .B) (hx : ¬F.family.gen (f i) ∣ x) :
    (batchBCoordinates F f good N i).unit false (image x) =
      tok (nonsquare (FirstPair.principal (F.family.gen (f i))) x) :=
  factorUnit_residue (markedFactor F (good i)).place _ x hx

end Batch

#print axioms PrimeNorms.split_sign
#print axioms batchBCoordinates
#print axioms batchBCoordinates_residue
end
end Seven.Tower.Uniform
