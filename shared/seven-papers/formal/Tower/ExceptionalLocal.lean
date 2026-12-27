import Tower.ExceptionalGeometry

namespace Seven.Tower.Pairing
open Polynomial Seven.Mumford RationalSites NeighborPicard
noncomputable section

namespace ExceptionalChart

variable {s : PairSeed} {v : Place} (T : ExceptionalChart s v)

local notation "K" => LocalClosure v
local notation "d" => algebraMap ℚ (LocalClosure v) s.twist

def ordinate : K[X] := C (s.localA v)*qpol T.h
def localIdeal : Ideal (Coordinate s.twist K) := curveGraph d T.W T.ordinate
def conjugateIdeal : Ideal (Coordinate s.twist K) := curveGraph d T.Wbar (-T.ordinate)

private theorem shade_support (x : AlgebraicClosure K) (hx : aeval x (T.W*T.Wbar) = 0) :
    aeval x (2*T.ordinate) ≠ 0 := by
  rw [ordinate,map_mul,map_mul,map_ofNat,aeval_C,aeval_qpol]
  exact mul_ne_zero (by norm_num) (mul_ne_zero ((_root_.map_ne_zero _).mpr (s.localA_ne v)) (T.support x hx).2.2.1)

theorem principal : s.sourceIdeal false (s.localA v) * T.localIdeal * Ideal.span {coordC d T.Wbar} =
    Ideal.span {coordY d-coordC d T.ordinate} * T.conjugateIdeal := by
  rw [← T.graph_left]
  apply conjugate_factor_from_support T.scale T.equation rfl
  intro x hx
  exact ⟨by rw [aeval_qpol]; exact (T.support x hx).1,T.shade_support x hx,(T.support x hx).2.2.2⟩

private theorem opposite (b : Bool) :
    let W := if b then T.Wbar else T.W
    curveGraph d W T.ordinate * curveGraph d W (-T.ordinate) = Ideal.span {coordC d W} := by
  let W := if b then T.Wbar else T.W
  have hW : W ∣ T.W*T.Wbar := by
    dsimp [W]
    split
    · exact dvd_mul_left _ _
    · exact dvd_mul_right _ _
  apply curveGraph_opposite
  · rw [show neighborPolynomial d - T.ordinate^2 = _ from T.equation]
    exact hW.trans (dvd_mul_left _ _)
  · apply coprime_over_closure
    intro x hx
    exact T.shade_support x (aeval_eq_zero_of_dvd_aeval_eq_zero hW hx)

theorem coordW_ne : coordC d T.W ≠ 0 := fun h => T.Wmonic.ne_zero (congrArg QuadraticAlgebra.re h)
theorem coordWbar_ne : coordC d T.Wbar ≠ 0 := fun h => T.WbarMonic.ne_zero (congrArg QuadraticAlgebra.re h)

theorem localUnit : IsUnit (T.localIdeal : FracIdeal (Coordinate s.twist K)) :=
  (invertible_of_opposite T.coordW_ne (T.opposite false)).1

theorem conjugateUnit : IsUnit (T.conjugateIdeal : FracIdeal (Coordinate s.twist K)) :=
  (invertible_of_opposite T.coordWbar_ne (T.opposite true)).2

def localDivisorClass : Pic s.twist K := idealClass T.localIdeal T.localUnit
def conjugateDivisorClass : Pic s.twist K := idealClass T.conjugateIdeal T.conjugateUnit

theorem conjugate_class :
    s.sourceClass false (s.localA v) (exceptional_localA_sq s v) + T.localDivisorClass = T.conjugateDivisorClass := by
  exact principal_comparison_class T.coordWbar_ne (graph_principal_ne_zero d T.ordinate)
    (s.source_unit false _ (exceptional_localA_sq s v)) T.localUnit T.conjugateUnit T.principal

theorem ordinate_action (g : LocalGalois v) :
    T.ordinate.map (Jacobian.gal v g).toRingEquiv.toRingHom =
      if (s.localBits v g).1 then -T.ordinate else T.ordinate := by
  let σ := (Jacobian.gal v g).restrictScalars ℚ
  change T.ordinate.map σ.toAlgHom.toRingHom = _
  rw [ordinate,Polynomial.map_mul,Polynomial.map_C,PairSeed.map_qpol]
  change C (Jacobian.gal v g (s.localA v))*qpol T.h = _
  rw [s.localA_action]
  split <;> simp [map_neg,neg_mul]

theorem localIdeal_action (g : LocalGalois v) :
    T.localIdeal.map (baseChange s.twist ((Jacobian.gal v g).restrictScalars ℚ).toAlgHom) =
      if (s.localBits v g).1 then T.conjugateIdeal else T.localIdeal := by
  rw [localIdeal,baseChange_graph]
  change curveGraph d (T.W.map (Jacobian.gal v g).toRingEquiv.toRingHom)
    (T.ordinate.map (Jacobian.gal v g).toRingEquiv.toRingHom) = _
  rw [T.action,T.ordinate_action]
  split <;> rfl

theorem class_action (g : LocalGalois v) :
    (geometric s.twist).localAct v g T.localDivisorClass =
      if (s.localBits v g).1 then T.conjugateDivisorClass else T.localDivisorClass := by
  let σ := (Jacobian.gal v g).restrictScalars ℚ
  let i := baseChange s.twist σ.toAlgHom
  have h := T.localIdeal_action g
  change T.localIdeal.map i = _ at h
  change (ClassGroup.map i (NeighborPicard.injective _ _)).toAdditive (idealClass T.localIdeal T.localUnit) = _
  cases hbit : (s.localBits v g).1 <;> simp only [hbit,Bool.false_eq_true,ite_false,ite_true] at h ⊢
  · have hu : IsUnit ((T.localIdeal.map i : Ideal (Coordinate s.twist K)) : FracIdeal (Coordinate s.twist K)) := by
      rw [h]; exact T.localUnit
    rw [map_idealClass _ _ _ _ hu]
    congr 1
  · have hu : IsUnit ((T.localIdeal.map i : Ideal (Coordinate s.twist K)) : FracIdeal (Coordinate s.twist K)) := by
      rw [h]; exact T.conjugateUnit
    rw [map_idealClass _ _ _ _ hu]
    congr 1

/-- The local conjugate-factor divisor trivializes the actual signed
    cocycle in the coefficient group, without requiring a local half. -/
theorem trivializes (g : LocalGalois v) :
    (geometric s.twist).embed v
      (signCochain (geometric s.twist) (s.sourcePoint false) (character s.a) (rational.res v g)) =
    @Sub.sub (Pic s.twist K) _ ((geometric s.twist).localAct v g T.localDivisorClass) T.localDivisorClass := by
  rw [T.class_action]
  have hb : character s.a (rational.res v g) = (s.localBits v g).1 := rfl
  unfold signCochain
  rw [hb]
  split
  · rw [s.sourcePoint_local]
    exact eq_sub_of_add_eq T.conjugate_class
  · rw [map_zero]
    change (0 : Pic s.twist K) = T.localDivisorClass - T.localDivisorClass
    exact (sub_self _).symm

theorem W_zero : T.W.eval 0 ≠ 0 := by
  have h := T.zero.1
  rw [eval_mul] at h
  exact left_ne_zero_of_mul h

theorem Wbar_zero : T.Wbar.eval 0 ≠ 0 := by
  have h := T.zero.1
  rw [eval_mul] at h
  exact right_ne_zero_of_mul h

theorem ordinate_zero : T.ordinate.eval 0 ≠ 0 := by
  rw [ordinate,eval_mul,Polynomial.eval_C]
  exact mul_ne_zero (s.localA_ne v) T.zero.2

theorem right_disjoint_W (b : Bool) : IsCoprime (if b then T.Wbar else T.W) (qpol s.right.U) := by
  apply coprime_over_closure
  intro x hx
  have hw : aeval x (T.W*T.Wbar) = 0 := by
    cases b <;> simp only [Bool.false_eq_true,ite_false,ite_true] at hx <;> rw [map_mul,hx]
    · exact zero_mul _
    · exact mul_zero _
  rw [aeval_qpol]
  exact (T.support x hw).2.1

theorem right_disjoint_left : IsCoprime (qpol s.left.U : K[X]) (qpol s.right.U) := by
  apply coprime_over_closure
  intro x hx
  rw [aeval_qpol] at hx ⊢
  exact s.source_disjoint x hx

theorem right_abscissa_zero : (qpol s.right.U : K[X]).eval 0 ≠ 0 := by
  rw [← show aeval (R:=K) (0:K) (qpol s.right.U) = (qpol s.right.U : K[X]).eval 0 by simp,aeval_qpol]
  exact source_support_away_from_zero _ (s.source_mem true)

theorem eval_second_ne : graphEvalInfinity (qpol s.right.U) T.W ≠ 0 := by
  apply div_ne_zero _ (pow_ne_zero 2 T.W_zero)
  exact ((isUnit_resultant_iff_isCoprime T.Wmonic).mpr (T.right_disjoint_W false)).ne_zero

end ExceptionalChart

#print axioms ExceptionalChart.principal
#print axioms ExceptionalChart.trivializes
#print axioms ExceptionalChart.eval_second_ne
end
end Seven.Tower.Pairing
