import Tower.PairingGoodAPGeometry
import Tower.PairingGoodLocalCups
import Tower.SignedApplication

namespace Seven.Tower.Pairing.Comparison
open Polynomial RationalSites Ambient Signed
noncomputable section

variable {V : Isogeny.Concrete} {Kum : Isogeny.KummerTheorem}
  {C : Curves.Charts V Kum} {I : Involutions}
  (T : Comparison C I) (AP : CanonicalGoodAP T.P)
  (s : PairSeed) (hx : (eigen s false).Soluble) (hy : (eigen s true).Soluble)

include T AP

/-- At every good nonsplit prime, evaluate the full local AP formula on
the constructed divisor, using the same `classAt` as `T.application`. -/
theorem good_nonsplit {p : ℕ} [hp : Fact p.Prime] (ho : ¬ p ∣ s.supportProduct)
    (hn : ¬ s.SplitAt (GoodPlace p)) :
    Nonempty (IntegralCups (T.application s hx hy).brauer p ((T.application s hx hy).localClass (GoodPlace p))) := by
  obtain ⟨Q⟩ := s.outside_quadratic ho hn
  let v := GoodPlace p
  let i : GoodQuadField Q.rightUnit →ₐ[ℚ] GoodClosure p := Q.rationalEmbedding
  have hi : GoodQuadOverCompletion i := Q.rationalEmbedding_scalar
  let M := AP.geometry p s.twist (s.outsideTwist ho) Q.rightUnit (s.goodCurveInput ho) Q.residue_irreducible i hi
  let D := signedAPGraphs s
  have hbits (g : LocalGalois v) : (D.bitsAt v g).1 = (D.bitsAt v g).2 :=
    PairSeed.GoodQuadratic.common_bits ho hn g
  have hact (g : LocalGalois v) (x : Q.Quad) : Jacobian.gal v g (i x) =
      i (if (D.bitsAt v g).2 then star x else x) := Q.rationalEmbedding_action g x
  let Hleft := s.ordinate false Q.leftRoot
  let Hright := s.ordinate true Q.rightRoot
  have hmapL : Hleft.map i.toRingHom = D.leftAt v := by
    rw [show D.leftAt v = s.ordinate false (s.localA v) from signed_ap_left_at s v]
    have hi : i Q.leftRoot = s.localA v := Q.rationalEmbedding_left
    exact (s.map_ordinate false i Q.leftRoot).trans (congrArg (s.ordinate false) hi)
  have hmapR : Hright.map i.toRingHom = D.rightAt v := by
    rw [show D.rightAt v = s.ordinate true (s.localB v) from signed_ap_right_at s v]
    have hi : i Q.rightRoot = s.localB v := Q.rationalEmbedding_right
    exact (s.map_ordinate true i Q.rightRoot).trans (congrArg (s.ordinate true) hi)
  have hleft : M.left D Hleft = s.leftDivisor M.chart Q.leftRoot := by
    unfold GoodAPGeometry.left PairSeed.leftDivisor PairSeed.affineSource PairSeed.sourceIdeal
    rw [show D.U Q.Quad = qpol s.left.U from signed_ap_U s _]
    rfl
  have hright : M.right D Hright = s.rightDivisor M.chart Q.rightRoot := by
    unfold GoodAPGeometry.right PairSeed.rightDivisor PairSeed.affineSource PairSeed.affineZero PairSeed.sourceIdeal
    rw [show D.Q Q.Quad = qpol s.right.U from signed_ap_Q s _]
    rfl
  have hrightBar : M.right D (-Hright) = s.rightDivisor M.chart (-Q.rightRoot) := by
    unfold GoodAPGeometry.right PairSeed.rightDivisor PairSeed.affineSource PairSeed.affineZero PairSeed.sourceIdeal
    rw [show D.Q Q.Quad = qpol s.right.U from signed_ap_Q s _]
    have h : -Hright = s.ordinate true (-Q.rightRoot) := by simp [Hright,PairSeed.ordinate,neg_mul,map_neg]
    rw [h]
    rfl
  have hF : M.rightFunction D = s.rightFunction M.chart := by
    unfold GoodAPGeometry.rightFunction PairSeed.rightFunction
    rw [show D.Q Q.Quad = qpol s.right.U from signed_ap_Q s _]
  obtain ⟨q,L,hq,_,hu1,hu2,_⟩ := Q.moved_evaluations M.chart ho M.frobenius M.reduceBase M.redConjugate
    M.systems M.evaluation M.graphConjugate M.infinityConjugate M.reducePic M.residueFrobenius
    M.picInvolutive M.picConjugate M.lang M.hensel M.double_surj M.double_inj
  have hpE : M.model.picConjugate (M.model.pic L.divisor)-M.model.pic L.divisor =
      M.model.pic (M.left D Hleft) := by rw [L.represents,hleft,hq]
  have hfdiv : M.model.div (Additive.ofMul L.function) =
      M.left D Hleft-(M.model.conjugate L.divisor-L.divisor) := by rw [hleft,L.div_function]
  have hQdiv : M.model.div (Additive.ofMul (M.rightFunction D)) = M.right D Hright+M.right D (-Hright) := by
    rw [hF,hright,hrightBar,s.div_rightFunction M.chart Q.rightRoot Q.right_square]
  have hR (w : Q.Quad) (hw : w^2 = algebraMap ℚ Q.Quad s.b) :=
    s.rightDivisor_reduction M.chart ho w hw (s.outsideTwist ho : ℤ_[p]) (s.outsideTwist_map ho (GoodClosure p))
  have hwbar : (-Q.rightRoot)^2 = algebraMap ℚ Q.Quad s.b := by simpa using Q.right_square
  have hQ := s.rightFunction_reduction M.chart ho Q.rightRoot Q.right_square
    (s.outsideTwist ho : ℤ_[p]) (s.outsideTwist_map ho (GoodClosure p))
  have hdegL : M.model.deg (M.left D Hleft) = 0 := by
    rw [hleft]
    exact s.leftDivisor_degree M.chart Q.leftRoot Q.left_square
  have hdegR (H : Q.Quad[X]) (hH : H ∈ ({Hright,-Hright} : Set Q.Quad[X])) : M.model.deg (M.right D H) = 0 := by
    rcases Set.mem_insert_iff.mp hH with rfl|hH
    · rw [hright]; exact s.rightDivisor_degree M.chart _ Q.right_square
    · rw [Set.mem_singleton_iff.mp hH,hrightBar]; exact s.rightDivisor_degree M.chart _ hwbar
  have hdisj₁ (H : Q.Quad[X]) (hH : H ∈ ({Hright,-Hright} : Set Q.Quad[X])) :
      Disjoint (M.model.reduction (M.model.div (Additive.ofMul L.function))) (M.model.reduction (M.right D H)) := by
    rcases Set.mem_insert_iff.mp hH with rfl|hH
    · rw [hright]; exact L.function_avoids.mono_right (hR _ Q.right_square)
    · rw [Set.mem_singleton_iff.mp hH,hrightBar]; exact L.function_avoids.mono_right (hR _ hwbar)
  have hdisj₂ (E : M.Divisor) (hE : E ∈ ({L.divisor,M.model.conjugate L.divisor} : Set M.Divisor)) :
      Disjoint (M.model.reduction (M.model.div (Additive.ofMul (M.rightFunction D)))) (M.model.reduction E) := by
    rw [hF]
    rcases Set.mem_insert_iff.mp hE with rfl|hE
    · exact (L.avoids.mono_right hQ).symm
    · rw [Set.mem_singleton_iff.mp hE]; exact (L.conjugate_avoids.mono_right hQ).symm
  obtain ⟨cocycle,rep⟩ := AP.formula p s.twist (s.outsideTwist ho) Q.rightUnit (s.goodCurveInput ho)
    Q.residue_irreducible i hi D (signed_ap_global s) (signed_ap_sha s hx hy) hbits hact Hleft Hright
    hmapL hmapR L.divisor L.function L.degree_zero hdegL hdegR hpE hfdiv hQdiv hdisj₁ hdisj₂
  obtain ⟨x,hx'⟩ := hu1
  obtain ⟨y,hy'⟩ := hu2
  obtain ⟨ε,hε⟩ := Q.correction_conjugate_in_intEmbedding ho
  let z : Q.IntQuadˣ := x/(y*ε)
  have hcochain : M.raw D Hright L.divisor L.function =
      LocalBrauerComparison.commonQuadraticCochain v (s.localB v) (Q.intEmbedding z) := by
    funext g h
    have cg : (s.localBits v g).1 = (s.localBits v g).2 := hbits g
    have hb (t : LocalGalois v) : (s.localBits v t).2 = localBit v (s.localB v) t := s.localB_bit v t
    have hxval : (M.evaluation.eval L.function (M.right D (-Hright)) : GoodClosure p) = Q.intEmbedding x := by
      rw [hrightBar,← hx']
      rfl
    have hyval : (M.evaluation.eval (M.rightFunction D) L.divisor : GoodClosure p) = Q.intEmbedding y := by
      rw [hF,← hy']
      rfl
    unfold GoodAPGeometry.raw LocalBrauerComparison.commonQuadraticCochain
    rw [hxval,hyval,← hb,← hb]
    change ((if (s.localBits v g).1 && (s.localBits v h).2 then Q.intEmbedding x else 1) /
      ((if (s.localBits v g).2 && (s.localBits v h).2 then Q.intEmbedding y else 1) *
        Jacobian.incl v (cochain s.correction s.correctionConjugate (s.localBits v g) (s.localBits v h)))) = _
    cases hg : (s.localBits v g).2 <;> cases hh : (s.localBits v h).2 <;>
      simp [cochain,epsilon,bit,cg,hg,hh]
    have hε' : Q.intEmbedding ε = Jacobian.incl v s.correctionConjugate := hε
    rw [← hε']
    have eq : (goodQuadUnitMap i) z = (goodQuadUnitMap i) x /
        ((goodQuadUnitMap i) y * (goodQuadUnitMap i) ε) := by
      simp [z,_root_.map_div]
    have h := congrArg (fun u : (GoodClosure p)ˣ => (u : GoodClosure p)) eq.symm
    simp only [Units.val_div_eq_div_val,Units.val_mul] at h
    exact h
  change LocalBrauerComparison.IsMultiplicativeCocycle v (M.raw D Hright L.divisor L.function) at cocycle
  change T.F.represents v (M.raw D Hright L.divisor L.function) (T.P.classAt (neighborAPCurve s.twist) D v) at rep
  rw [hcochain] at cocycle rep
  exact Q.integralCups_of_unit T.F hn z _ cocycle rep

/-- The only additional data are the universal geometric construction
and the full canonical local formula for the same AP classes. -/
theorem outside : GoodRows (T.application s hx hy) := by
  intro p hp ho
  by_cases hn : s.SplitAt (GoodPlace p)
  · exact Or.inl hn
  · exact Or.inr (good_nonsplit T AP s hx hy ho hn)

theorem outside_localClass_zero {p : ℕ} [Fact p.Prime] (ho : ¬ p ∣ s.supportProduct) :
    (T.application s hx hy).localClass (GoodPlace p) = 0 := by
  rcases outside T AP s hx hy p ho with hs|hgood
  · obtain ⟨H⟩ := T.atSplit s hx hy (GoodPlace p) hs
    exact H.zero hs
  · obtain ⟨H⟩ := hgood
    exact H.zero (s.outside_odd ho)

theorem compare_with_moving : Curves.AP C I := compare T (fun seed hl hr => outside T AP seed hl hr)

#print axioms good_nonsplit
#print axioms outside
#print axioms outside_localClass_zero
#print axioms compare_with_moving
end
end Seven.Tower.Pairing.Comparison
