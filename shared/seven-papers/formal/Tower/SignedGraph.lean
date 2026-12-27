import Tower.SignedHalfAction
import Tower.ExceptionalGlobal

namespace Seven.Tower.Pairing
open Polynomial RationalSites Primes.Data Seven.Mumford NeighborPicard
noncomputable section

variable (s : PairSeed) (v : Place) (m : completion v)

local notation "M₁" => locScalar v m
local notation "K₁" => LocalClosure v
local notation "e₁" => s.localA v
local notation "W₁" => halfAbscissa s.halfInput M₁
local notation "H₁" => halfOrdinate s.halfInput M₁ e₁
local notation "d₁" => algebraMap ℚ K₁ s.twist

def apHalf (hm : QPoly.eval m s.halfInput.D = 0) : APLocalGraph (neighborAPCurve s.twist) (signedAPGraphs s) v := by
  have use := s.half_use v m hm
  have regular := s.half_avoids M₁ use.root
  have mon : (W₁).Monic := by rw [half_abscissa_eq]; exact quadratic_monic _ _
  have deg : (W₁).natDegree = 2 := by rw [half_abscissa_eq]; exact quadratic_natDegree _ _
  have domain := half_eval_domain (s.traceChecks.sound M₁ use.root) (s.localA_ne v)
  refine ⟨W₁,H₁,W₁,⟨mon,mon⟩,⟨deg,deg⟩,s.half_divides _ _ use.root use.ordinateSq,?_,?_,?_,?_,?_,?_⟩
  · change IsCoprime W₁ (neighborPolynomial d₁)
    rw [neighbor_eq]
    obtain ⟨a,b,h⟩ := regular.2
    have hd : d₁ ≠ 0 := (_root_.map_ne_zero _).mpr s.twist_ne
    refine ⟨a,b*C (d₁)⁻¹,?_⟩
    rw [mul_assoc b,← mul_assoc (C (d₁)⁻¹),← map_mul,inv_mul_cancel₀ hd,map_one,one_mul]
    exact h
  · rw [signed_ap_Q,signed_ap_right_at]
    exact ⟨regular.1.symm,domain.1,domain.2.1,s.denom_ne _ _ _ use.root use.ordinateSq use.rightSq⟩
  · rw [signed_ap_Q]
    exact ⟨regular.1,domain.1⟩
  · intro g
    dsimp only
    rw [signed_ap_U,signed_ap_left_at,(s.slope_action v m g).1,(s.slope_action v m g).2]
    rw [show (signedAPGraphs s).bitsAt v g = s.localBits v g from rfl]
    split
    · have eq : -H₁ = halfOrdinate s.halfInput M₁ (-e₁) := by
        simp [halfOrdinate,neg_mul,map_neg]
      rw [eq]
      exact use.first
    · rfl
  · dsimp only
    rw [signed_ap_Q,signed_ap_right_at]
    have h : s.ordinate true (-s.localB v) = -s.ordinate true (s.localB v) := by
      simp [PairSeed.ordinate,map_neg,neg_mul]
    rw [← h]
    exact use.second
  · obtain ⟨u,hu⟩ := s.slope_trivializes v m hm
    have a : IsUnit ((signedAPGraphs s).leftIdeal (neighborAPCurve s.twist) :
        FracIdeal ((neighborAPCurve s.twist).Affine L)) := by
      rw [signed_ap_left_ideal]
      exact s.source_unit false _ (RationalSites.sq _)
    refine ⟨u,a,fun g => ?_⟩
    rw [signed_ap_left_class]
    exact hu g

theorem apHalf_raw (hm : QPoly.eval m s.halfInput.D = 0) :
    (apHalf s v m hm).raw = halfRepresentative s v m := by
  funext g h
  unfold APLocalGraph.raw halfRepresentative
  rw [signed_ap_Q,signed_ap_right_at]
  have e (u : LocalGalois v) : (signedAPGraphs s).bitsAt v u = s.localBits v u := rfl
  have c : Jacobian.incl v ((signedAPGraphs s).ε (rational.res v g) (rational.res v h)) =
      cochain (Jacobian.incl v s.correction) (Jacobian.incl v s.correctionConjugate)
        (s.localBits v g) (s.localBits v h) := by
    change Jacobian.incl v (cochain s.correction s.correctionConjugate (s.localBits v g)
      (s.localBits v h)) = _
    rw [cochain,cochain,map_mul,map_zpow₀,map_zpow₀]
  simp only [e,c,halfCups,show (apHalf s v m hm).W = W₁ from rfl,
    show (apHalf s v m hm).denom = W₁ from rfl, show (apHalf s v m hm).H = H₁ from rfl]
  cases (s.localBits v g).1 <;> cases (s.localBits v g).2 <;> cases (s.localBits v h).2 <;>
    simp [bit]

end
#print axioms apHalf_raw
end Seven.Tower.Pairing
