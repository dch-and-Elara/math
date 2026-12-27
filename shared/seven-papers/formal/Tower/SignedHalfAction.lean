import Tower.SignedSupport

namespace Seven.Tower.Pairing
open Polynomial RationalSites Seven.Mumford NeighborPicard
noncomputable section

private theorem slope_eval {K E : Type*} [Field K] [Field E] [Algebra ℚ K] [Algebra ℚ E]
    (φ : K →ₐ[ℚ] E) (m : K) (p : QPoly) : φ (QPoly.eval m p) = QPoly.eval (φ m) p := by
  induction p with
  | nil => simp
  | cons c p ih => simp only [QPoly.eval,map_add,map_mul,AlgHom.commutes,ih]

private theorem slope_specialize {K E : Type*} [Field K] [Field E] [Algebra ℚ K] [Algebra ℚ E]
    (φ : K →ₐ[ℚ] E) (m : K) (p : BPoly) :
    (BPoly.specialize m p).map φ.toRingHom = BPoly.specialize (φ m) p := by
  induction p with
  | nil => simp
  | cons c p ih =>
    rw [BPoly.specialize_cons,BPoly.specialize_cons,Polynomial.map_add,Polynomial.map_mul,
      Polynomial.map_C,Polynomial.map_X,ih]
    exact congrArg (fun x => C x + X * BPoly.specialize (φ m) p) (slope_eval φ m c)


namespace PairSeed
variable (s : PairSeed) (v : Place) (m : completion v)
local notation "e₁" => s.localA v
local notation "W₁" => halfAbscissa s.halfInput (locScalar v m)
local notation "H₁" => halfOrdinate s.halfInput (locScalar v m) (s.localA v)

theorem slope_action (g : LocalGalois v) :
    let i := (Jacobian.gal v g).toRingEquiv.toRingHom
    (W₁).map i = W₁ ∧ (H₁).map i = (if (s.localBits v g).1 then -H₁ else H₁) := by
  let φ := ((Jacobian.gal v g).restrictScalars ℚ).toAlgHom
  have hM : φ (locScalar v m) = locScalar v m := (Jacobian.gal v g).commutes m
  have he : φ e₁ = if (s.localBits v g).1 then -e₁ else e₁ := s.localA_action v g
  change (W₁).map φ.toRingHom = W₁ ∧ (H₁).map φ.toRingHom = _
  simp only [halfAbscissa,halfOrdinate,Polynomial.map_mul,Polynomial.map_C,slope_specialize,hM]
  refine ⟨trivial,?_⟩
  change C (φ (s.localA v)) * BPoly.specialize (locScalar v m) s.halfInput.h =
    if (s.localBits v g).1 then -H₁ else H₁
  rw [he]
  split <;> simp [halfOrdinate]

theorem slope_unit (hm : QPoly.eval m s.halfInput.D = 0) :
    IsUnit (s.halfIdeal (locScalar v m) e₁ : FracIdeal (Coordinate s.twist (LocalClosure v))) := by
  have u := s.half_use v m hm
  have hW : (W₁).Monic := by rw [half_abscissa_eq]; exact quadratic_monic _ _
  have h := (s.half_graph _ _ u.root u.ordinateSq).2
  exact (invertible_of_opposite (fun hz => hW.ne_zero (congrArg QuadraticAlgebra.re hz)) h).1

theorem slope_trivializes (hm : QPoly.eval m s.halfInput.D = 0) :
    ∃ u : IsUnit (s.halfIdeal (locScalar v m) e₁ : FracIdeal (Coordinate s.twist (LocalClosure v))),
    ∀ g, (geometric s.twist).embed v
        (signCochain (geometric s.twist) (s.sourcePoint false) (character s.a) (rational.res v g)) =
          (geometric s.twist).localAct v g (idealClass (s.halfIdeal (locScalar v m) e₁) u) -
            (show (geometric s.twist).L v from idealClass (s.halfIdeal (locScalar v m) e₁) u) := by
  let i := IsScalarTower.toAlgHom ℚ (completion v) (Jacobian.Lᵥ v)
  let M := i m
  let e := Jacobian.incl v (root s.a)
  have hM : QPoly.eval M s.halfInput.D = 0 := by rw [← slope_eval,hm,map_zero]
  have he : e^2 = algebraMap ℚ (Jacobian.Lᵥ v) s.a := by
    rw [← map_pow,RationalSites.sq,AlgHom.commutes]
  let E : Pic s.twist (Jacobian.Lᵥ v) := s.halfClass M e hM he
  refine ⟨s.slope_unit v m hm,?_⟩
  refine sign_local_half (geometric s.twist) (s.sourcePoint false) (character s.a) v E ?_ ?_
  · rw [s.sourcePoint_local]
    exact s.source_add_half M e hM he
  · intro g
    let g' := (Jacobian.gal v g).restrictScalars ℚ
    change send s.twist g'.toAlgHom (s.halfClass M e hM he) = _
    rw [s.send_halfClass]
    have hM' : g' M = M := (Jacobian.gal v g).commutes m
    have hE' : g' e = if character s.a (rational.res v g) then -e else e := by
      change Jacobian.gal v g (Jacobian.incl v (root s.a)) = _
      rw [← Jacobian.commutes,quadratic_root_sign]
      split <;> simp [e]
    cases hbit : character s.a (rational.res v g)
    · simp only [hbit,Bool.false_eq_true,ite_false] at hE' ⊢
      change s.halfClass (g' M) (g' e) _ _ = s.halfClass M e hM he
      congr 1
    · simp only [hbit,ite_true] at hE' ⊢
      change s.halfClass (g' M) (g' e) _ _ = -s.halfClass M e hM he
      refine Eq.trans ?_ (s.halfClass_neg M e hM he)
      congr 1

end PairSeed
end
#print axioms PairSeed.slope_action
#print axioms PairSeed.slope_trivializes
end Seven.Tower.Pairing
