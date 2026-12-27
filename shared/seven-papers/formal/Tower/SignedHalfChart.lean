import Tower.SignedHalfCups

namespace Seven.Tower.Pairing
open Polynomial RationalSites Seven.Mumford NeighborPicard
noncomputable section
namespace PairSeed
variable (s : PairSeed) {K : Type} [Field K] [Algebra ℚ K]

/-- The two points of W are simple and avoid the branch locus, the
first and second supports, and the zeros at which a denominator is used. -/
def Separated (m : K) :=
  let P := s.halfInput
  let W := quadratic (QPoly.eval m P.wLinear) (QPoly.eval m P.wConstant)
  m ≠ 0 ∧ QPoly.eval m P.wConstant ≠ 0 ∧ QPoly.eval m P.h0 ≠ 0 ∧
    (QPoly.eval m P.wLinear)^2 - 4*QPoly.eval m P.wConstant ≠ 0 ∧
    W.resultant (qpol s.left.U) ≠ 0 ∧ W.resultant (qpol f) ≠ 0 ∧
    W.resultant (qpol s.right.U) ≠ 0

theorem separated (m : K) (hm : QPoly.eval m s.halfInput.D = 0) : s.Separated m := by
  have h : ∀ p ∈ halfSupports s.halfInput [BPoly.lift s.right.U], QPoly.eval m p ≠ 0 := by
    intro p hp
    cases s with
    | minus79 => exact support1027_at_root m hm p (List.mem_append_left _ hp)
    | common85121 | positive85121 | positive3617 =>
      apply support19_at_root m hm p
      apply List.mem_append_left
      simp only [halfSupports,List.mem_append,List.mem_map,List.mem_cons,List.not_mem_nil,
        or_false,right,halfInput] at hp ⊢
      grind
  obtain ⟨a,b,c,d,h⟩ := half_chart_of_support s.halfInput m [BPoly.lift s.right.U] h
  refine ⟨a,b,c,d,?_,?_,?_⟩
  · rw [← specialize_lift]
    apply h
    have he : s.left = s.halfInput.P := by cases s <;> rfl
    rw [he]
    exact List.mem_cons_self
  · rw [← specialize_lift]
    exact h _ (by simp)
  · rw [← specialize_lift]
    exact h _ (by simp)

structure HalfUse (v : Place) (m : completion v) : Prop where
  root : QPoly.eval (locScalar v m) s.halfInput.D = 0
  simple : s.Separated (locScalar v m)
  ordinateSq : (s.localA v)^2 = algebraMap ℚ (LocalClosure v) s.a
  rightSq : (s.localB v)^2 = algebraMap ℚ (LocalClosure v) s.b
  localHalf : s.sourceClass false (s.localA v) ordinateSq +
    (2:ℕ) • s.halfClass (locScalar v m) (s.localA v) root ordinateSq = 0
  first : let d := algebraMap ℚ (LocalClosure v) s.twist
          let M := locScalar v m
          let e := s.localA v
          let W := halfAbscissa s.halfInput M
          let H := halfOrdinate s.halfInput M e
          s.sourceIdeal false e * s.halfIdeal M e * Ideal.span {coordC d W} =
            Ideal.span {coordY d-coordC d H} * s.halfIdeal M (-e)
  second : let d := algebraMap ℚ (LocalClosure v) s.twist
           let e := s.localB v
           s.sourceIdeal true e * s.sourceIdeal true (-e) * Ideal.span {coordC d (X^2)} =
             Ideal.span {coordC d (qpol s.right.U)} * curveGraph d X 0 ^ 4
  principal : ∃ E : (geometric s.twist).L v, ∀ g,
    (geometric s.twist).embed v
      (signCochain (geometric s.twist) (s.sourcePoint false) (character s.a) (rational.res v g)) =
        (geometric s.twist).localAct v g E - E

theorem half_use (v : Place) (m : completion v) (hm : QPoly.eval m s.halfInput.D = 0) :
    s.HalfUse v m := by
  have h : QPoly.eval (locScalar v m) s.halfInput.D = 0 := by rw [← local_qpoly_map,hm,map_zero]
  have ha : (s.localA v)^2 = algebraMap ℚ (LocalClosure v) s.a := by
    rw [localA,← map_pow,RationalSites.sq,AlgHom.commutes]
  have hb : (s.localB v)^2 = algebraMap ℚ (LocalClosure v) s.b := by
    rw [localB,← map_pow,RationalSites.sq,AlgHom.commutes]
  exact ⟨h,s.separated _ h,ha,hb,s.source_add_half _ _ h ha,s.half_principal_quotient _ _ h ha,
    s.right_principal_quotient _ hb,s.half_localizes v m hm⟩

end PairSeed
end
#print axioms PairSeed.half_use
end Seven.Tower.Pairing
