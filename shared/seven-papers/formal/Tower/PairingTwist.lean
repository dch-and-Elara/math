import Tower.PairingRepresentatives
import Tower.NeighborPoints
import Mathlib.Algebra.QuadraticAlgebra.Basic

namespace Seven.Tower.Pairing
open Polynomial RationalSites Primes.Data NeighborPicard Seven.Tower.Norm
noncomputable section

variable {K E : Type} [Field K] [Field E] [Algebra ℚ K] [Algebra ℚ E]
variable {d : ℚ} [NeZero d]

private theorem twist_root_ne (r : K) (h : r^2 = algebraMap ℚ K d) : r ≠ 0 := by
  intro hz
  exact (map_ne_zero (algebraMap ℚ K)).mpr (NeZero.ne d) (h.symm.trans (by simp [hz]))

/-- The change of ordinate from the explicit (Y^2=d f(X)) chart to
the chart used by `RicNeighbor`. Its pullback sends (Y_d) to (rY_1). -/
def scaleCoordinate (r : K) (hr : r^2 = algebraMap ℚ K d) :
    Coordinate d K ≃+* RicNeighbor.Coord K := by
  let u : K[X]ˣ := Units.map (C : K →+* K[X]) (Units.mk0 r (twist_root_ne r hr))
  refine (QuadraticAlgebra.changeGeneratorEquiv (neighborPolynomial (1:K)) 0 u 0 ?_ ?_).toRingEquiv
  · change neighborPolynomial (algebraMap ℚ K d) =
      (u : K[X])^2 * neighborPolynomial (1 : K) - (u : K[X]) * 0 * 0 - 0^2
    simp [u,neighbor_eq,← map_pow,hr]
  · simp

theorem scaleCoordinate_re (r : K) (hr : r^2 = algebraMap ℚ K d) (z : Coordinate d K) :
    (scaleCoordinate r hr z).re = z.re := by simp [scaleCoordinate]

theorem scaleCoordinate_im (r : K) (hr : r^2 = algebraMap ℚ K d) (z : Coordinate d K) :
    (scaleCoordinate r hr z).im = C r * z.im := by simp [scaleCoordinate,mul_comm]

theorem scaleCoordinate_natural (φ : K →ₐ[ℚ] E) (r : K) (hr : r^2 = algebraMap ℚ K d) :
    (RicNeighbor.baseChange φ.toRingHom).comp (scaleCoordinate r hr).toRingHom =
      (scaleCoordinate (φ r) (by rw [← map_pow,hr,AlgHom.commutes])).toRingHom.comp (baseChange d φ) := by
  apply RingHom.ext
  intro z
  apply QuadraticAlgebra.ext
  · simp [RicNeighbor.baseChange,baseChange,scaleCoordinate_re]
  · simp [RicNeighbor.baseChange,baseChange,scaleCoordinate_im,Polynomial.map_mul,Polynomial.map_C]

def scalePic (r : K) (hr : r^2 = algebraMap ℚ K d) : Pic d K →+ RicNeighbor.Pic K :=
  (ClassGroup.map (scaleCoordinate r hr).toRingHom (scaleCoordinate r hr).injective).toAdditive

set_option backward.isDefEq.respectTransparency false in
theorem scalePic_natural (φ : K →ₐ[ℚ] E) (r : K) (hr : r^2 = algebraMap ℚ K d)
    (z : Pic d K) :
    RicNeighbor.send φ.toRingHom (scalePic r hr z) =
      scalePic (φ r) (by rw [← map_pow,hr,AlgHom.commutes]) (send d φ z) := by
  let f := scaleCoordinate r hr
  let g := scaleCoordinate (φ r) (by rw [← map_pow,hr,AlgHom.commutes])
  change ClassGroup.map (RicNeighbor.baseChange φ.toRingHom) (RicNeighbor.injective φ.toRingHom)
      (ClassGroup.map f.toRingHom f.injective z.toMul) =
    ClassGroup.map g.toRingHom g.injective
      (ClassGroup.map (baseChange d φ) (NeighborPicard.injective d φ) z.toMul)
  refine (ClassGroup.map_map f.toRingHom f.injective (RicNeighbor.baseChange φ.toRingHom)
    (RicNeighbor.injective φ.toRingHom) z.toMul).trans ?_
  refine Eq.trans ?_ (ClassGroup.map_map (baseChange d φ) (NeighborPicard.injective d φ)
    g.toRingHom g.injective z.toMul).symm
  congr 2
  exact scaleCoordinate_natural φ r hr

/-- The hyperelliptic involution on the untwisted affine chart. The action
on its ideal class group is the general Picard comparison in Geometry.md. -/
def ordinateInvolution :
    RicNeighbor.Coord K ≃+* RicNeighbor.Coord K :=
  (QuadraticAlgebra.starAlgEquiv (a:=neighborPolynomial (1:K)) (b:=0)).toRingEquiv

theorem scaleCoordinate_neg (r : K) (hr : r^2 = algebraMap ℚ K d) :
    (ordinateInvolution : RicNeighbor.Coord K ≃+* RicNeighbor.Coord K).toRingHom.comp
      (scaleCoordinate r hr).toRingHom =
      (scaleCoordinate (-r) (by simpa using hr)).toRingHom := by
  apply RingHom.ext
  intro z
  apply QuadraticAlgebra.ext
  · simp [ordinateInvolution,scaleCoordinate_re]
  · simp [ordinateInvolution,scaleCoordinate_im,neg_mul]

set_option backward.isDefEq.respectTransparency false in
/-- On the odd complete model an orbit of the involution plus its conjugate
is a fiber of (X), hence twice infinity. Hypothesis `negates` is this
general Jacobian identification on the actual affine Picard group. -/
theorem scalePic_neg (negates : ∀ x : RicNeighbor.Pic K,
    (ClassGroup.map (ordinateInvolution (K:=K)).toRingHom
      (ordinateInvolution (K:=K)).injective).toAdditive x = -x)
    (r : K) (hr : r^2 = algebraMap ℚ K d) (z : Pic d K) :
    scalePic (-r) (by simpa using hr) z = -scalePic r hr z := by
  rw [← negates]
  let f := scaleCoordinate r hr
  let g := scaleCoordinate (-r) (by simpa using hr)
  let ω : RicNeighbor.Coord K ≃+* RicNeighbor.Coord K := ordinateInvolution
  change ClassGroup.map g.toRingHom g.injective z.toMul =
    ClassGroup.map ω.toRingHom ω.injective (ClassGroup.map f.toRingHom f.injective z.toMul)
  refine Eq.trans ?_ (ClassGroup.map_map f.toRingHom f.injective ω.toRingHom ω.injective z.toMul).symm
  congr 2
  exact (scaleCoordinate_neg r hr).symm

def InvolutionIdentified (K : Type) [Field K] : Prop :=
  ∀ x : RicNeighbor.Pic K,
    (ClassGroup.map (ordinateInvolution (K:=K)).toRingHom
      (ordinateInvolution (K:=K)).injective).toAdditive x = -x

private theorem scalePic_congr {r r' : K} (h : r = r')
    (hr : r^2 = algebraMap ℚ K d) (hr' : r'^2 = algebraMap ℚ K d) (z : Pic d K) :
    scalePic r hr z = scalePic r' hr' z := by
  subst r'
  rfl

set_option maxHeartbeats 900000 in
/-- Transfer the signed cohomology representatives to the exact
coefficient system used by `Ambient.right`. The only geometric input is
the general action of the hyperelliptic involution on degree-zero classes. -/
def toTwistedNeighbor (d : ℚ) [NeZero d] (h : InvolutionIdentified L)
    (hv : ∀ v : Place, InvolutionIdentified (Jacobian.Lᵥ v)) :
    (geometric d).Hom (twisted RicNeighbor.geometric d) where
  f := scalePic (root d) (RationalSites.sq d)
  fv v := scalePic (Jacobian.incl v (root d)) (by rw [← map_pow,RationalSites.sq,AlgHom.commutes])
  eqv g x := by
    change Pic d L at x
    let r := root d
    have hr := RationalSites.sq d
    have hs := scalePic_natural (d:=d) g.toAlgHom r hr x
    have he := quadratic_root_sign d g
    change scalePic r hr (send d g.toAlgHom x) =
      ((if character d g then -RicNeighbor.send g.toAlgHom.toRingHom
        else RicNeighbor.send g.toAlgHom.toRingHom) (scalePic r hr x))
    cases hb : character d g
    · simp only [hb,Bool.false_eq_true,ite_false] at he ⊢
      exact (scalePic_congr he.symm _ _ _).trans hs.symm
    · simp only [hb,ite_true,AddMonoidHom.neg_apply] at he ⊢
      have hz := (hs.trans (scalePic_congr he _ _ _)).trans (scalePic_neg h r hr (send d g.toAlgHom x))
      exact (neg_eq_iff_eq_neg.mpr hz).symm
  eqv_v v g x := by
    change Pic d (Jacobian.Lᵥ v) at x
    let r := Jacobian.incl v (root d)
    have hr : r^2 = algebraMap ℚ (Jacobian.Lᵥ v) d := by
      rw [← map_pow,RationalSites.sq,AlgHom.commutes]
    let g' := (Jacobian.gal v g).restrictScalars ℚ
    have hs := scalePic_natural (d:=d) g'.toAlgHom r hr x
    have he : g' r = if character d (rational.res v g) then -r else r := by
      change Jacobian.gal v g (Jacobian.incl v (root d)) = _
      rw [← Jacobian.commutes,quadratic_root_sign]
      split <;> simp [r]
    change scalePic r hr (send d g'.toAlgHom x) =
      ((if character d (rational.res v g) then -RicNeighbor.send g'.toAlgHom.toRingHom
        else RicNeighbor.send g'.toAlgHom.toRingHom) (scalePic r hr x))
    cases hb : character d (rational.res v g)
    · simp only [hb,Bool.false_eq_true,ite_false] at he ⊢
      exact (scalePic_congr he.symm _ _ _).trans hs.symm
    · simp only [hb,ite_true,AddMonoidHom.neg_apply] at he ⊢
      have hz := (hs.trans (scalePic_congr he _ _ _)).trans
        (scalePic_neg (hv v) r hr (send d g'.toAlgHom x))
      exact (neg_eq_iff_eq_neg.mpr hz).symm
  nat v x :=
    (scalePic_natural (d:=d) (Jacobian.incl v) (root d) (RationalSites.sq d) x).symm

#print axioms scaleCoordinate_natural
#print axioms scaleCoordinate_neg
#print axioms scalePic_natural
#print axioms toTwistedNeighbor
end
end Seven.Tower.Pairing
