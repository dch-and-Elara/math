import Tower.PairingOutside
import Tower.PairingFactorGraphs
import Tower.PairingNeighbor

namespace Seven.Tower.Pairing
open Polynomial Seven.Mumford NeighborPicard
noncomputable section

namespace PairSeed

instance (s : PairSeed) : NeZero s.twist := ⟨s.twist_ne⟩

def source (s : PairSeed) (right : Bool) : MumfordPair := if right then s.right else s.left
def sourceK (s : PairSeed) (right : Bool) : QPoly := if right then s.rightK else s.leftK
def radicand (s : PairSeed) (right : Bool) : ℚ := if right then s.b else s.a
def sourceScale (s : PairSeed) (right : Bool) : ℚ := if right then s.scale else 1

theorem source_identity (s : PairSeed) (right : Bool) :
    CurveIdentity (s.source right) (s.sourceK right) := by
  cases right
  · exact s.leftIdentity
  · exact s.rightIdentity

theorem source_mem (s : PairSeed) (right : Bool) : s.source right ∈ [P1,P2,P3,P4] := by
  cases s <;> cases right <;> simp [source,left,right]

theorem source_transport (s : PairSeed) (right : Bool) :
    -(s.source right).A * s.radicand right * (s.sourceScale right)^2 = s.twist := by
  cases right
  · simpa [source,radicand,sourceScale] using s.transport.1
  · exact s.transport.2

theorem radicand_ne (s : PairSeed) (right : Bool) : s.radicand right ≠ 0 := by
  cases right
  · exact s.a_ne
  · exact s.b_ne

theorem source_disjoint (s : PairSeed) {K : Type*} [Field K] [Algebra ℚ K]
    (x : K) (hx : QPoly.eval x s.left.U = 0) : QPoly.eval x s.right.U ≠ 0 := by
  obtain ⟨h24,h12,h13⟩ := source_cross_support x
  cases s
  · exact h24 hx
  · exact h13 hx
  · exact h12 hx
  · exact h12 hx

variable {K E : Type} [Field K] [Algebra ℚ K] [Field E] [Algebra ℚ E]

def ordinate (s : PairSeed) (right : Bool) (e : K) : K[X] :=
  C (e * algebraMap ℚ K (s.sourceScale right)) * qpol (s.source right).V

def sourceIdeal (s : PairSeed) (right : Bool) (e : K) : Ideal (Coordinate s.twist K) :=
  curveGraph (algebraMap ℚ K s.twist) (qpol (s.source right).U) (s.ordinate right e)

private theorem source_equation (s : PairSeed) (right : Bool) (e : K)
    (he : e^2 = algebraMap ℚ K (s.radicand right)) :
    (s.ordinate right e)^2 + C (-(algebraMap ℚ K s.twist)) * qpol f =
      qpol (s.source right).U *
        (C (e * algebraMap ℚ K (s.sourceScale right))^2 * qpol (s.sourceK right)) := by
  let u := e * algebraMap ℚ K (s.sourceScale right)
  have ht : -(algebraMap ℚ K (s.source right).A) * u^2 = algebraMap ℚ K s.twist := by
    rw [show u^2 = e^2 * (algebraMap ℚ K (s.sourceScale right))^2 by rw [mul_pow],
      he,← map_pow,← map_neg,← mul_assoc,← map_mul,← map_mul,s.source_transport]
  have h := congrArg (aeval (R:=ℚ) (X : K[X])) (s.source_identity right)
  change aeval (R:=ℚ) (X : K[X]) (_ ^ 2 + _ * _) = aeval (R:=ℚ) (X : K[X]) (_ * _) at h
  simp only [map_add,map_mul,map_pow,aeval_C,aeval_polynomial] at h
  change qpol (s.source right).V ^ 2 + (algebraMap ℚ K[X]) (s.source right).A * qpol f =
    qpol (s.source right).U * qpol (s.sourceK right) at h
  rw [IsScalarTower.algebraMap_apply ℚ K K[X],Polynomial.algebraMap_eq] at h
  rw [ordinate,← ht,neg_mul,neg_neg]
  change (C u * qpol (s.source right).V)^2 +
    C ((algebraMap ℚ K (s.source right).A) * u^2) * qpol f = _
  rw [show C ((algebraMap ℚ K (s.source right).A) * u^2) =
    C (algebraMap ℚ K (s.source right).A) * C u^2 by rw [map_mul,map_pow]]
  change _ = qpol (s.source right).U * (C u ^ 2 * qpol (s.sourceK right))
  linear_combination C u^2*h

/-- The source graph is a finite divisor over its abscissa algebra. -/
theorem source_abscissa_dvd (s : PairSeed) (right : Bool) (e : K)
    (he : e^2 = algebraMap ℚ K (s.radicand right)) :
    qpol (s.source right).U ∣ neighborPolynomial (algebraMap ℚ K s.twist) - (s.ordinate right e)^2 := by
  obtain eq := s.source_equation right e he
  rw [map_neg,neg_mul] at eq
  refine ⟨-(C (e * algebraMap ℚ K (s.sourceScale right))^2 * qpol (s.sourceK right)),?_⟩
  rw [neighbor_eq]
  linear_combination -eq

theorem source_graph_opposite (s : PairSeed) (right : Bool) (e : K)
    (he : e^2 = algebraMap ℚ K (s.radicand right)) :
    s.sourceIdeal right e * s.sourceIdeal right (-e) =
      Ideal.span {coordC (algebraMap ℚ K s.twist) (qpol (s.source right).U)} := by
  let d := algebraMap ℚ K s.twist
  let U : K[X] := qpol (s.source right).U
  let H := s.ordinate right e
  have hd : d ≠ 0 := fun h => s.twist_ne ((algebraMap ℚ K).injective (h.trans (map_zero _).symm))
  have h : U ∣ neighborPolynomial d - H^2 := s.source_abscissa_dvd right e he
  have hc : IsCoprime U (2*H) := by
    apply coprime_over_closure
    intro x hx hn
    let : CharZero (AlgebraicClosure K) := Algebra.charZero_of_charZero ℚ (AlgebraicClosure K)
    obtain ⟨V,hV⟩ := h
    have hD : aeval x (neighborPolynomial d - H^2) = 0 := by rw [hV,map_mul,hx,zero_mul]
    have hn' : aeval x H = 0 := by
      rw [map_mul,map_ofNat] at hn
      exact (mul_eq_zero.mp hn).resolve_left (by norm_num)
    rw [neighbor_eq,map_sub,map_mul,aeval_C,aeval_qpol,map_pow,hn',zero_pow (by decide),sub_zero] at hD
    have hD' : algebraMap K (AlgebraicClosure K) d ≠ 0 := fun e => hd
      ((algebraMap K (AlgebraicClosure K)).injective (e.trans (map_zero _).symm))
    exact (branch_support x _ (s.source_mem right) (by simpa [U,aeval_qpol] using hx)).1
      ((mul_eq_zero.mp hD).resolve_left hD')
  have hneg : s.ordinate right (-e) = -H := by simp [H,ordinate,neg_mul,map_neg]
  change curveGraph d U H * curveGraph d U (s.ordinate right (-e)) = _
  rw [hneg]
  exact curveGraph_opposite d U H h hc

theorem source_coord_ne_zero (s : PairSeed) (right : Bool) :
    coordC (algebraMap ℚ K s.twist) (qpol (K:=K) (s.source right).U) ≠ 0 := by
  intro h
  have hu : qpol (K:=K) (s.source right).U = 0 := congrArg QuadraticAlgebra.re h
  exact source_support_away_from_zero _ (s.source_mem right)
    (by rw [← aeval_qpol (K:=K) (E:=K),hu,map_zero])

theorem source_unit (s : PairSeed) (right : Bool) (e : K)
    (he : e^2 = algebraMap ℚ K (s.radicand right)) :
    IsUnit (s.sourceIdeal right e : FracIdeal (Coordinate s.twist K)) :=
  (invertible_of_opposite (s.source_coord_ne_zero right) (s.source_graph_opposite right e he)).1

def sourceClass (s : PairSeed) (right : Bool) (e : K) (he : e^2 = algebraMap ℚ K (s.radicand right)) :
    Pic s.twist K := idealClass (s.sourceIdeal right e) (s.source_unit right e he)

theorem source_class_neg (s : PairSeed) (right : Bool) (e : K)
    (he : e^2 = algebraMap ℚ K (s.radicand right)) :
    s.sourceClass right (-e) (by simpa using he) = -(s.sourceClass right e he) := by
  apply eq_neg_of_add_eq_zero_right
  simpa only [sourceClass,pow_one,one_nsmul] using principal_product_class
    (by simpa only [pow_one] using s.source_graph_opposite right e he)
    (s.source_coord_ne_zero right) (s.source_unit right e he)
    (s.source_unit right (-e) (by simpa using he)) (n:=1)

theorem map_qpol (φ : K →ₐ[ℚ] E) (P : QPoly) : (qpol (K:=K) P).map φ.toRingHom = qpol P := by
  induction P with
  | nil => simp [qpol]
  | cons c P ih =>
    simp only [qpol,QPoly.eval] at ih ⊢
    rw [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_X,ih]
    have h (c : ℚ) : (algebraMap ℚ K[X]) c = C ((algebraMap ℚ K) c) := by
      rw [IsScalarTower.algebraMap_apply ℚ K K[X],Polynomial.algebraMap_eq]
    rw [h,Polynomial.map_C,show φ.toRingHom (algebraMap ℚ K c) = algebraMap ℚ E c from φ.commutes c,
      IsScalarTower.algebraMap_apply ℚ E E[X],Polynomial.algebraMap_eq]

theorem map_ordinate (s : PairSeed) (right : Bool) (φ : K →ₐ[ℚ] E) (e : K) :
    (s.ordinate right e).map φ.toRingHom = s.ordinate right (φ e) := by
  unfold ordinate
  rw [Polynomial.map_mul,Polynomial.map_C,map_mul,map_qpol,
    show φ.toRingHom (algebraMap ℚ K (s.sourceScale right)) = _ from φ.commutes _]
  rfl

theorem send_sourceClass (s : PairSeed) (right : Bool) (φ : K →ₐ[ℚ] E) (e : K)
    (he : e^2 = algebraMap ℚ K (s.radicand right)) :
    send s.twist φ (s.sourceClass right e he) =
      s.sourceClass right (φ e) (by rw [← map_pow,he,AlgHom.commutes]) := by
  have h : (s.sourceIdeal right e).map (baseChange s.twist φ) = s.sourceIdeal right (φ e) := by
    unfold sourceIdeal
    rw [baseChange_graph,map_qpol,s.map_ordinate]
  unfold send sourceClass
  have hU := s.source_unit right (φ e) (by rw [← map_pow,he,AlgHom.commutes])
  rw [← h] at hU
  rw [map_idealClass _ _ _ _ hU]
  congr 1

#print axioms source_graph_opposite
#print axioms source_class_neg
#print axioms send_sourceClass
end PairSeed
end
end Seven.Tower.Pairing
