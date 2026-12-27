import Tower.PairingGoodAP

/-! The moving argument on a smooth proper curve over a DVR. The inputs
describe linear systems and closed-point evaluation for any such curve.
The forbidden set, geometric divisors and functions are supplied separately. -/
namespace Seven.Tower.Pairing
open scoped BigOperators
noncomputable section

variable {D J Z F : Type*} [AddCommGroup D] [AddCommGroup J] [CommGroup F]

/-- The divisor class and the support of the horizontal closure on the
special fibre. Here `J` may be the full Picard group. The exactness axiom
is the definition of linear equivalence over the field of definition. -/
structure GoodDivisorModel (D J Z F : Type*) [AddCommGroup D] [AddCommGroup J] [CommGroup F] where
  deg : D →+ ℤ
  pic : D →+ J
  div : Additive F →+ D
  principal_class : ∀ f, pic (div f) = 0
  principal : ∀ d, deg d = 0 → pic d = 0 → ∃ f : F, div (Additive.ofMul f) = d
  reduction : D → Set Z
  red_add : ∀ d e, reduction (d+e) ⊆ reduction d ∪ reduction e
  red_neg : ∀ d, reduction (-d) ⊆ reduction d
  red_nsmul : ∀ (n : ℕ) d, reduction (n • d) ⊆ reduction d
  infinity : D
  redInfinity : Z
  infinity_deg : deg infinity = 1
  infinity_red : reduction infinity ⊆ {redInfinity}
  conjugate : D ≃+ D
  picConjugate : J ≃+ J
  redConjugate : Z ≃ Z
  deg_conjugate : ∀ d, deg (conjugate d) = deg d
  pic_conjugate : ∀ d, pic (conjugate d) = picConjugate (pic d)
  red_conjugate : ∀ d, reduction (conjugate d) ⊆ redConjugate '' reduction d

namespace GoodDivisorModel

variable (M : GoodDivisorModel D J Z F)

def Avoids (d : D) (B : Set Z) : Prop := Disjoint (M.reduction d) B

theorem avoids_sub {d e : D} {B : Set Z} (hd : M.Avoids d B) (he : M.Avoids e B) :
    M.Avoids (d-e) B := by
  refine Set.disjoint_left.mpr (fun z hz hB => ?_)
  rw [sub_eq_add_neg] at hz
  rcases M.red_add _ _ hz with h|h
  · exact Set.disjoint_left.mp hd h hB
  · exact Set.disjoint_left.mp he (M.red_neg _ h) hB

theorem avoids_conjugate {d : D} {B : Set Z} (hd : M.Avoids d B)
    (hB : ∀ z, M.redConjugate z ∈ B → z ∈ B) : M.Avoids (M.conjugate d) B := by
  refine Set.disjoint_left.mpr (fun z hz hzB => ?_)
  obtain ⟨x,hx,rfl⟩ := M.red_conjugate d hz
  exact Set.disjoint_left.mp hd hx (hB x hzB)

theorem avoids_infinity_nsmul {B : Set Z} (hInf : M.redInfinity ∉ B) (n : ℕ) :
    M.Avoids (n • M.infinity) B := by
  refine Set.disjoint_left.mpr (fun z hz hB => hInf ?_)
  have e := M.infinity_red (M.red_nsmul n M.infinity hz)
  have eq : z = M.redInfinity := e
  exact eq ▸ hB

/-- Data furnished by the high twist of an extended line bundle. The
restriction map is a map of underlying types: global sections over a DVR
are not a vector space over the residue field. Restriction is indexed by
closed points of the forbidden locus, so conjugate geometric fibres do
not require independent values. -/
structure LinearSystem (q : J) (B : Set Z) where
  twist : ℕ
  Section : Type
  ClosedPoint : Type
  Fibre : ClosedPoint → Type
  nonzero : ∀ z, Fibre z → Prop
  nonzero_exists : ∀ z, ∃ u : Fibre z, nonzero z u
  restrict : Section → ∀ z, Fibre z
  restrict_surjective : Function.Surjective restrict
  zeroDivisor : Section → D
  degree : ∀ a, (∀ z, nonzero z (restrict a z)) → M.deg (zeroDivisor a) = twist
  class_eq : ∀ a, (∀ z, nonzero z (restrict a z)) →
    M.pic (zeroDivisor a) = q + twist • M.pic M.infinity
  avoids : ∀ a, (∀ z, nonzero z (restrict a z)) → M.Avoids (zeroDivisor a) B

/-- Choose all fibre values simultaneously, lift the section, and
subtract the twist at the rational infinity section. -/
theorem LinearSystem.move {q : J} {B : Set Z} (L : M.LinearSystem q B)
    (hInf : M.redInfinity ∉ B) : ∃ E, M.deg E = 0 ∧ M.pic E = q ∧ M.Avoids E B := by
  let targets (z : L.ClosedPoint) : L.Fibre z := Classical.choose (L.nonzero_exists z)
  obtain ⟨a,ha⟩ := L.restrict_surjective targets
  have hn (z : L.ClosedPoint) : L.nonzero z (L.restrict a z) := by
    rw [ha]
    exact Classical.choose_spec (L.nonzero_exists z)
  refine ⟨L.zeroDivisor a-L.twist • M.infinity,?_,?_,?_⟩
  · rw [map_sub,map_nsmul,M.infinity_deg,L.degree a hn,nsmul_eq_mul,mul_one,sub_self]
  · rw [map_sub,map_nsmul,L.class_eq a hn,add_sub_cancel_right]
  · exact M.avoids_sub (L.avoids a hn) (M.avoids_infinity_nsmul hInf L.twist)

/-- The actual moved representative and its principal correction. The
second avoidance is with respect to the support of the right function. -/
structure MovedDivisor (P : D) (q : J) (B : Set Z) where
  divisor : D
  function : F
  degree_zero : M.deg divisor = 0
  represents : M.pic divisor = q
  avoids : M.Avoids divisor B
  conjugate_avoids : M.Avoids (M.conjugate divisor) B
  div_function : M.div (Additive.ofMul function) = P-(M.conjugate divisor-divisor)
  function_avoids : M.Avoids (M.div (Additive.ofMul function)) B

/-- Application to a local divisor cocycle. The class equation is the
input local coboundary equation, which can come from local solubility or
from Lang's theorem followed by smooth lifting at good reduction. -/
theorem move_with_principal {P : D} {q : J} {B : Set Z} (L : M.LinearSystem q B)
    (hInf : M.redInfinity ∉ B) (hB : ∀ z, M.redConjugate z ∈ B → z ∈ B)
    (hP : M.deg P = 0) (hPpic : M.pic P = M.picConjugate q-q) (hPavoid : M.Avoids P B) :
    Nonempty (M.MovedDivisor P q B) := by
  obtain ⟨E,hdeg,hq,hE⟩ := LinearSystem.move M L hInf
  have hτE := M.avoids_conjugate hE hB
  obtain ⟨f,hf⟩ := M.principal (P-(M.conjugate E-E)) (by simp [hP,M.deg_conjugate])
    (by simp [hPpic,M.pic_conjugate,hq])
  exact ⟨⟨E,f,hdeg,hq,hE,hτE,hf,by rw [hf]; exact M.avoids_sub hPavoid (M.avoids_sub hτE hE)⟩⟩

end GoodDivisorModel

/-- Lang on the geometric residue Jacobian followed by smooth Hensel
lifting. A Lang preimage of an anti-invariant element is rational over
the quadratic residue extension since it is fixed by Frobenius squared. -/
theorem good_involutive_coboundary {J B : Type*} [AddCommGroup J] [AddCommGroup B]
    (red : J →+ B) (τ : J ≃+ J) (φ : B ≃+ B)
    (hτ : Function.Involutive τ) (hred : ∀ q, red (τ q) = φ (red q))
    (lang : Function.Surjective (fun b : B => φ b-b))
    (liftPoint : ∀ b, φ (φ b) = b → ∃ q, red q = b)
    (h2surj : ∀ x ∈ red.ker, ∃ y ∈ red.ker, (2:ℕ) • y = x)
    (h2inj : ∀ x ∈ red.ker, (2:ℕ) • x = 0 → x = 0)
    (P : J) (hP : τ P = -P) : ∃ q, τ q-q = P := by
  obtain ⟨b,hb⟩ := lang (red P)
  change φ b-b = red P at hb
  have he : φ (red P) = -red P := by rw [← hred,hP,map_neg]
  have hc : φ (φ b) - φ b = -red P := by rw [← map_sub,hb,he]
  have hd : φ (φ b) = b := calc
    _ = (φ (φ b)-φ b)+(φ b-b)+b := by abel
    _ = b := by rw [hb,hc,neg_add_cancel,zero_add]
  obtain ⟨q,hq⟩ := liftPoint b hd
  exact lift_involutive_coboundary red τ φ hτ hred h2surj h2inj P q hP (by rw [hq,hb])

variable {U G : Type*} [CommGroup U] [CommGroup G]

/-- Closed-point version of vertical cancellation. In the norm of an
evaluation at a point of degree `k`, the constant contributes `c^k`.
The weights here are divisor coefficients, so that degree zero is the
sum of coefficients times the point degrees. -/
theorem norm_weighted_evaluation_units {Pts : Type*} (pts : Finset Pts)
    (mult degree : Pts → ℤ) (j : U →* G) (c : G) (pointNorm : Pts → G)
    (h : ∀ i ∈ pts, ∃ u, pointNorm i = c ^ degree i * j u)
    (hdeg : ∑ i ∈ pts, degree i * mult i = 0) :
    (∏ i ∈ pts, pointNorm i ^ mult i) ∈ j.range := by
  classical
  let u (i : Pts) : U := if hi : i ∈ pts then Classical.choose (h i hi) else 1
  have he (i : Pts) (hi : i ∈ pts) : pointNorm i = c ^ degree i * j (u i) := by
    simpa [u,hi] using Classical.choose_spec (h i hi)
  have hc (s : Finset Pts) : ∏ i ∈ s, c ^ (degree i * mult i) =
      c ^ (∑ i ∈ s, degree i * mult i) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih => rw [Finset.prod_insert hi,Finset.sum_insert hi,ih,zpow_add]
  refine ⟨∏ i ∈ pts, u i ^ mult i,?_⟩
  calc
    j _ = ∏ i ∈ pts, j (u i) ^ mult i := by simp only [map_prod,map_zpow]
    _ = (∏ i ∈ pts, (c ^ (degree i * mult i)) * j (u i) ^ mult i) := by
      rw [Finset.prod_mul_distrib,hc,hdeg,zpow_zero,one_mul]
    _ = ∏ i ∈ pts, pointNorm i ^ mult i := by
      exact Finset.prod_congr rfl (fun i hi => by rw [he i hi,mul_zpow,zpow_mul])

namespace GoodDivisorModel

variable (M : GoodDivisorModel D J Z F)

/-- The DVR evaluation data for closed points. `point_unit` is the local
regularity criterion on the normal surface, applied after removing the
order along the special fibre, followed by the residue-field norm. -/
structure ClosedPointEvaluation (Pts : Type*) (j : U →* G) where
  points : D → Finset Pts
  pointDegree : Pts → ℤ
  multiplicity : D → Pts → ℤ
  degree_eq : ∀ d, M.deg d = ∑ i ∈ points d, pointDegree i * multiplicity d i
  vertical : F → G
  pointNorm : F → Pts → G
  point_unit : ∀ (f : F) (d : D) (i : Pts), i ∈ points d →
    Disjoint (M.reduction (M.div (Additive.ofMul f))) (M.reduction d) →
    ∃ u, pointNorm f i = vertical f ^ pointDegree i * j u

variable {Pts : Type*} {j : U →* G} {M}

def ClosedPointEvaluation.eval (A : M.ClosedPointEvaluation Pts j) (f : F) (d : D) : G :=
  ∏ i ∈ A.points d, A.pointNorm f i ^ A.multiplicity d i

theorem ClosedPointEvaluation.in_units (A : M.ClosedPointEvaluation Pts j) (f : F) (d : D)
    (hd : M.deg d = 0)
    (h : Disjoint (M.reduction (M.div (Additive.ofMul f))) (M.reduction d)) :
    A.eval f d ∈ j.range :=
  norm_weighted_evaluation_units _ _ _ j _ _ (fun i hi => A.point_unit f d i hi h)
    ((A.degree_eq d).symm.trans hd)

/-- The two unit evaluations for the actual moved and right functions.
`Q` may be either signed right divisor because both signs are covered
by `B`. `rightFun` has the same permissible support. -/
theorem MovedDivisor.eval_in_units {P : D} {q : J} {B : Set Z}
    (E : M.MovedDivisor P q B) (A : M.ClosedPointEvaluation Pts j)
    (Q : D) (hQdeg : M.deg Q = 0) (hQ : M.reduction Q ⊆ B)
    (rightFun : F) (hF : M.reduction (M.div (Additive.ofMul rightFun)) ⊆ B) :
    A.eval E.function Q ∈ j.range ∧ A.eval rightFun E.divisor ∈ j.range :=
  ⟨A.in_units _ _ hQdeg (E.function_avoids.mono_right hQ),
    A.in_units _ _ E.degree_zero (E.avoids.mono_right hF).symm⟩

end GoodDivisorModel

#print axioms GoodDivisorModel.LinearSystem.move
#print axioms GoodDivisorModel.move_with_principal
#print axioms good_involutive_coboundary
#print axioms norm_weighted_evaluation_units
#print axioms GoodDivisorModel.MovedDivisor.eval_in_units
end
end Seven.Tower.Pairing
