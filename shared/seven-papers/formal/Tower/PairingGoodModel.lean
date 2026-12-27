import Tower.PairingGoodAP
import Tower.PairingBranch
import Tower.PairingSource

/-! Concrete charts and source support on the integral odd model. The
polynomials defining the finite source supports are kept with their integer
numerators, so they can be compared in both characteristics. -/
namespace Seven.Tower.Pairing
open Polynomial Seven.Mumford
noncomputable section

namespace PairSeed

def modelUDen (s : PairSeed) (right : Bool) : ℕ :=
  match s, right with
  | .minus79, false | .positive85121, true | .positive3617, true => 4
  | .minus79, true | .common85121, true => 1
  | _, _ => 25

def modelVDen (s : PairSeed) (right : Bool) : ℕ :=
  match s.modelUDen right with
  | 4 => 8
  | 25 => 125
  | _ => 1

def modelU {R : Type*} [CommRing R] (s : PairSeed) (right : Bool) (x : R) : R :=
  if right then s.reducedRight x else s.reducedLeft x

def modelV {R : Type*} [CommRing R] (s : PairSeed) (right : Bool) (x : R) : R :=
  match s, right with
  | .minus79, false | .positive85121, true | .positive3617, true => 2133-20145*x
  | .minus79, true => 72+360*x
  | .common85121, true => 304*x
  | _, _ => 2052-20292*x

theorem model_den_units (s : PairSeed) {p : ℕ} [Fact p.Prime] (ho : ¬ p ∣ s.supportProduct)
    (right : Bool) : PadicUnit p (s.modelUDen right) ∧ PadicUnit p (s.modelVDen right) := by
  have hn (n : ℕ) (hn : n ∣ s.supportProduct) : PadicUnit p (n : ℚ) :=
    PadicUnit.natCast (fun h => ho (h.trans hn))
  have h₂ := hn 2 (by cases s <;> decide)
  have h₅ := hn 5 (by cases s <;> decide)
  have h₄ : PadicUnit p 4 := by convert h₂.mul h₂ using 1; norm_num
  have h₂₅ : PadicUnit p 25 := by convert h₅.mul h₅ using 1; norm_num
  have h₈ : PadicUnit p 8 := by convert h₄.mul h₂ using 1; norm_num
  have h₁₂₅ : PadicUnit p 125 := by convert h₂₅.mul h₅ using 1; norm_num
  cases s <;> cases right <;> constructor <;>
    first | exact h₄ | exact h₂₅ | exact h₈ | exact h₁₂₅ | exact PadicUnit.one

theorem model_uv (s : PairSeed) (right : Bool) {K : Type*} [Field K] [Algebra ℚ K] (x : K) :
    s.modelU right x = (s.modelUDen right : K) * QPoly.eval x (s.source right).U ∧
    s.modelV right x = (s.modelVDen right : K) * QPoly.eval x (s.source right).V := by
  let : CharZero K := Algebra.charZero_of_charZero ℚ K
  cases s <;> cases right <;> constructor <;>
    simp [modelU,modelV,modelUDen,modelVDen,reducedLeft,reducedRight,redU1,redU2,redU3,redU4,
      source,left,PairSeed.right,P1,P2,P3,P4,QPoly.eval] <;> ring

theorem map_modelU {R S : Type*} [CommRing R] [CommRing S] (i : R →+* S)
    (s : PairSeed) (right : Bool) (x : R) : i (s.modelU right x) = s.modelU right (i x) := by
  cases s <;> cases right <;> simp [modelU,reducedLeft,reducedRight,redU1,redU2,redU3,redU4,map_ofNat]

theorem map_modelV {R S : Type*} [CommRing R] [CommRing S] (i : R →+* S)
    (s : PairSeed) (right : Bool) (x : R) : i (s.modelV right x) = s.modelV right (i x) := by
  cases s <;> cases right <;> simp [modelV,map_ofNat]

theorem modelU_shape (s : PairSeed) (right : Bool) {R : Type*} [CommRing R] :
    ∃ b c : ℤ, ∀ x : R, s.modelU right x = (s.modelUDen right : R)*x^2+(b:R)*x+(c:R) := by
  cases s <;> cases right
  · refine ⟨-105,9,?_⟩
    intro x; simp [modelU,modelUDen,reducedLeft,redU2]; ring
  · refine ⟨-30,-3,?_⟩
    intro x; simp [modelU,modelUDen,reducedRight,redU4]; ring
  · refine ⟨-114,9,?_⟩
    intro x; simp [modelU,modelUDen,reducedLeft,redU1]; ring
  · refine ⟨-22,-11,?_⟩
    intro x; simp [modelU,modelUDen,reducedRight,redU3]; ring
  · refine ⟨-114,9,?_⟩
    intro x; simp [modelU,modelUDen,reducedLeft,redU1]; ring
  · refine ⟨-105,9,?_⟩
    intro x; simp [modelU,modelUDen,reducedRight,redU2]; ring
  · refine ⟨-114,9,?_⟩
    intro x; simp [modelU,modelUDen,reducedLeft,redU1]; ring
  · refine ⟨-105,9,?_⟩
    intro x; simp [modelU,modelUDen,reducedRight,redU2]; ring

/-- A geometric root of the actual source abscissa is integral. This uses
the checked vanishing equation and the unit leading coefficient. -/
theorem model_abscissa_integral (s : PairSeed) {p : ℕ} [Fact p.Prime]
    (ho : ¬ p ∣ s.supportProduct) (right : Bool) {K : Type*} [Field K]
    [Algebra ℚ K] [Algebra ℤ_[p] K] (x : K)
    (hx : QPoly.eval x (s.source right).U = 0) : IsIntegral ℤ_[p] x := by
  obtain ⟨b,c,h⟩ := s.modelU_shape (R := K) right
  let i := algebraMap ℤ_[p] K
  have he : s.modelU right x = i (s.modelUDen right : ℤ_[p])*x^2+i (b:ℤ_[p])*x+i (c:ℤ_[p]) := by
    simpa [i] using h x
  have hu : IsUnit (s.modelUDen right : ℤ_[p]) := by
    obtain ⟨u,hu⟩ := (s.model_den_units ho right).1
    have e : (u : ℤ_[p]) = (s.modelUDen right : ℤ_[p]) := by
      apply Subtype.coe_injective (p := fun x : ℚ_[p] => ‖x‖ ≤ 1)
      change ((u : ℤ_[p]) : ℚ_[p]) = ((s.modelUDen right : ℤ_[p]) : ℚ_[p])
      rw [hu,map_natCast,PadicInt.coe_natCast]
    exact e ▸ u.isUnit
  let u := hu.unit
  let v : ℤ_[p] := ↑u⁻¹
  have hv : i v * i (s.modelUDen right : ℤ_[p]) = 1 := by
    rw [← map_mul,← hu.unit_spec]
    exact (congrArg i u.inv_val).trans (map_one i)
  refine ⟨X^2+(C (v*(b:ℤ_[p]))*X+C (v*(c:ℤ_[p]))), ?_, ?_⟩
  · apply (monic_X_pow 2).add_of_left
    compute_degree!
  · change (aeval x) _ = 0
    simp only [map_add,map_mul,map_pow,aeval_X,aeval_C]
    rw [(s.model_uv right x).1,hx,mul_zero] at he
    have ee := congrArg (fun z => i v*z) he
    simp only [mul_zero,mul_add,← mul_assoc,hv,one_mul] at ee
    simpa [i,add_assoc,mul_assoc] using ee.symm

/-- Over any valuation-ring extension, an integral source abscissa
specializes to the corresponding actual cleared polynomial. -/
theorem model_abscissa_specializes (s : PairSeed) (right : Bool)
    {R K k : Type*} [CommRing R] [Field K] [Algebra ℚ K] [CommRing k]
    (i : R →+* K) (hi : Function.Injective i) (red : R →+* k) (x : R)
    (hx : QPoly.eval (i x) (s.source right).U = 0) : s.modelU right (red x) = 0 := by
  have h : s.modelU right x = 0 := hi (by
    rw [s.map_modelU,(s.model_uv right (i x)).1,hx,mul_zero,map_zero])
  rw [← s.map_modelU,h,map_zero]

end PairSeed

/-- The inverse chart at the section, with coordinates `(t,z)` where
`t = 1/x` and `z = y/x^3`. -/
def curveInf {R : Type*} [CommRing R] (t : R) :=
  t*(1-60*t+798*t^2-3852*t^3+297*t^4)

def curveInfDeriv {R : Type*} [CommRing R] (t : R) :=
  1-120*t+2394*t^2-15408*t^3+1485*t^4

theorem curve_chart_change {K : Type*} [Field K] {d x y : K} (hx : x ≠ 0)
    (hy : y^2 = d*curveF x) : (y/x^3)^2 = d*curveInf x⁻¹ := by
  rw [div_pow,hy]
  unfold curveF curveInf
  field_simp

theorem curve_infinity_polynomial {K : Type*} [Field K] (d : K) :
    infinityPolynomial d = C d * curveInf (X : K[X]) := rfl

/-- Identity on the overlap of the two integral charts. Both coordinate
algebras are free of rank two on the respective charts of the x-line. -/
theorem curve_glue {R : Type*} [CommRing R] {x t : R} (h : x*t = 1) :
    t^6*curveF x = curveInf t := by
  calc
    _ = t*(x*t)^5-60*t^2*(x*t)^4+798*t^3*(x*t)^3-3852*t^4*(x*t)^2+297*t^5*(x*t) := by
      unfold curveF
      ring
    _ = _ := by rw [h]; unfold curveInf; ring

theorem curve_infinity_conditions {K : Type*} [Field K] (d : K) (hd : d ≠ 0) :
    (∀ z : K, z^2 = d*curveInf 0 ↔ z = 0) ∧
    (derivative (infinityPolynomial d)).eval 0 ≠ 0 := by
  constructor
  · simp [curveInf]
  · simpa [infinityPolynomial,derivative_mul,derivative_sub,derivative_add,derivative_pow,
      derivative_X] using hd

theorem curve_infinity_overlap {K : Type*} [Field K] (t : K) (ht : t ≠ 0) :
    curveInf t = t^6*curveF t⁻¹ ∧
    curveInfDeriv t = 6*t^5*curveF t⁻¹ - t^4*curveDeriv t⁻¹ := by
  unfold curveInf curveF curveInfDeriv curveDeriv
  constructor
  · field_simp
  · field_simp
    ring

theorem infinity_derivative {K : Type*} [Field K] (d t : K) :
    (derivative (infinityPolynomial d)).eval t = d*curveInfDeriv t := by
  simp [infinityPolynomial,curveInfDeriv,derivative_mul,derivative_add,derivative_sub,derivative_pow]
  ring_nf
  simp

theorem finite_derivative {K : Type*} [Field K] (d x : K) :
    (derivative (neighborPolynomial d)).eval x = d*curveDeriv x := by
  simp [neighborPolynomial,curveDeriv,derivative_mul,derivative_add,derivative_sub,derivative_pow]
  ring_nf
  simp

/-- Integrality of the affine chart is geometric, since the twist stays
nonzero over every residue extension and the degree is odd. -/
theorem good_fibre_domain {p : ℕ} [Fact p.Prime] {k : Type*} [Field k] [Algebra (ZMod p) k]
    (D : ℤ_[p]ˣ) : IsDomain (Neighbor (algebraMap (ZMod p) k (PadicInt.toZMod (D : ℤ_[p])))) := by
  have hd : algebraMap (ZMod p) k (PadicInt.toZMod (D : ℤ_[p])) ≠ 0 :=
    (_root_.map_ne_zero _).mpr ((D.isUnit.map (PadicInt.toZMod : ℤ_[p] →+* ZMod p)).ne_zero)
  let : NeZero (algebraMap (ZMod p) k (PadicInt.toZMod (D : ℤ_[p]))) := ⟨hd⟩
  exact neighborDomain _

/-- The whole second chart satisfies the same special-fibre smoothness
criterion. Away from its origin this follows from the coordinate
change and the checked Bézout certificate on the first chart. -/
theorem PairSeed.good_infinity_conditions (s : PairSeed) {p : ℕ} [hp : Fact p.Prime]
    (ho : ¬ p ∣ s.supportProduct) {k : Type*} [Field k] [Algebra (ZMod p) k]
    (D : ℤ_[p]ˣ) (t z : k)
    (hz : z^2 = algebraMap (ZMod p) k (PadicInt.toZMod (D : ℤ_[p])) * curveInf t) :
    2*z ≠ 0 ∨ (derivative (infinityPolynomial
      (algebraMap (ZMod p) k (PadicInt.toZMod (D : ℤ_[p]))))).eval t ≠ 0 := by
  let d := algebraMap (ZMod p) k (PadicInt.toZMod (D : ℤ_[p]))
  change z^2 = d * curveInf t at hz
  by_cases ht : t = 0
  · subst t
    have hd : d ≠ 0 := (_root_.map_ne_zero _).mpr
      ((D.isUnit.map (PadicInt.toZMod : ℤ_[p] →+* ZMod p)).ne_zero)
    exact Or.inr (curve_infinity_conditions d hd).2
  have h := curve_infinity_overlap t ht
  have he : (z/t^3)^2 = d*curveF t⁻¹ := by
    rw [div_pow,hz,h.1]
    field_simp
  rcases (s.good_affine_conditions ho t⁻¹ D (z/t^3) he).1 with hz'|hd'
  · exact Or.inl (fun he => hz' (by rw [← mul_div_assoc,he,zero_div]))
  · by_cases hnz : z = 0
    · have hd : d ≠ 0 := fun he => hd' (by change d*curveDeriv t⁻¹ = 0; rw [he,zero_mul])
      have hf : curveF t⁻¹ = 0 := by
        rw [hnz,zero_pow (by decide : 2 ≠ 0),h.1,← mul_assoc] at hz
        exact (mul_eq_zero.mp hz.symm).resolve_left (mul_ne_zero hd (pow_ne_zero _ ht))
      rw [infinity_derivative,h.2,hf,mul_zero,zero_sub]
      exact Or.inr (mul_ne_zero hd (neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ ht)
        (fun e => hd' (by change d*curveDeriv t⁻¹ = 0; rw [e,mul_zero])))))
    · have h₂' : (2 : ZMod p) ≠ 0 := by
        rw [← Nat.cast_ofNat,ne_eq,ZMod.natCast_eq_zero_iff]
        exact fun h₂ => s.outside_odd ho ((Nat.dvd_prime_two_le Nat.prime_two hp.out.two_le).1 h₂)
      have h₂ : (2 : k) ≠ 0 := by
        simpa only [map_ofNat] using (_root_.map_ne_zero (algebraMap (ZMod p) k)).mpr h₂'
      exact Or.inl (mul_ne_zero h₂ hnz)

theorem map_curveF {R S : Type*} [CommRing R] [CommRing S] (i : R →+* S) (x : R) :
    i (curveF x) = curveF (i x) := by simp [curveF,map_ofNat]

/-- Both affine coordinates of any point lying over an integral source
abscissa are integral. The ordinate follows from its monic curve equation. -/
theorem model_ordinate_integral {R K : Type*} [CommRing R] [Field K] [Algebra R K]
    (d : R) {x y : K} (hx : IsIntegral R x) (hy : y^2 = algebraMap R K d*curveF x) :
    IsIntegral R y := by
  let z : integralClosure R K := ⟨x,hx⟩
  let c : integralClosure R K := algebraMap R _ d * curveF z
  have hcy : algebraMap (integralClosure R K) K c = y^2 := by
    change algebraMap (integralClosure R K) K (algebraMap R _ d * curveF z) = _
    rw [map_mul,map_curveF,← IsScalarTower.algebraMap_apply]
    exact hy.symm
  apply isIntegral_trans (A := integralClosure R K)
  refine ⟨X^2-C c, ?_, ?_⟩
  · apply Monic.sub_of_left (monic_X_pow 2)
    compute_degree!
  · change (aeval y) _ = 0
    simp [hcy]

namespace PairSeed

variable {k : Type*} [Field k]

/-- The entire geometric vertical locus above the abscissa roots. Both
ordinate signs are included, even if they coincide after reduction. -/
def reducedSource (s : PairSeed) (right : Bool) (d : k) : Set (k × k) :=
  {q | q.2^2 = d*curveF q.1 ∧ s.modelU right q.1 = 0}

/-- Infinity is represented by `none`. The finite forbidden locus is
the right graph's two signs and the branch point `(0,0)`. -/
def goodForbidden (s : PairSeed) (d : k) : Set (Option (k × k)) :=
  insert (some (0,0)) (some '' s.reducedSource true d)

theorem reducedSource_finite (s : PairSeed) {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) k]
    (ho : ¬ p ∣ s.supportProduct) (right : Bool) (d : k) : (s.reducedSource right d).Finite := by
  let U := s.modelU right (X : k[X])
  have eu (x : k) : U.eval x = s.modelU right x := by
    simpa [U] using s.map_modelU (evalRingHom x) right (X : k[X])
  have hu : U ≠ 0 := by
    intro e
    obtain ⟨_,_,h₁,h₂⟩ := s.outside_geometry ho (0:k)
    have eq := eu 0
    rw [e,eval_zero] at eq
    cases right
    · exact h₁ eq.symm
    · exact h₂ eq.symm
  apply Set.Finite.of_finite_fibers Prod.fst
  · apply (Polynomial.finite_setOfPred_isRoot hu).subset
    rintro x ⟨q,hq,rfl⟩
    exact (eu q.1).trans hq.2
  · intro x hx
    let Y : k[X] := X^2-C (d*curveF x)
    have hY : Y.Monic := (monic_X_pow 2).sub_of_left (by compute_degree!)
    apply ((Polynomial.finite_setOfPred_isRoot hY.ne_zero).image (Prod.mk x)).subset
    rintro ⟨x',y⟩ ⟨hxy,hx'⟩
    change x' = x at hx'
    subst x'
    refine ⟨y,?_,rfl⟩
    change Y.eval y = 0
    have he : y^2 = d*curveF x := hxy.1
    simp [Y,he]

theorem goodForbidden_finite (s : PairSeed) {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) k]
    (ho : ¬ p ∣ s.supportProduct) (d : k) : (s.goodForbidden d).Finite :=
  ((s.reducedSource_finite ho true d).image some).insert _

theorem goodForbidden_infinity (s : PairSeed) (d : k) : none ∉ s.goodForbidden d := by
  simp [goodForbidden]

theorem goodForbidden_zero (s : PairSeed) (d : k) : some (0,0) ∈ s.goodForbidden d := by
  simp [goodForbidden]

theorem goodForbidden_left (s : PairSeed) {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) k]
    (ho : ¬ p ∣ s.supportProduct) (d : k) :
    Disjoint (some '' s.reducedSource false d) (s.goodForbidden d) := by
  refine Set.disjoint_left.mpr ?_
  rintro _ ⟨⟨x,y⟩,h,rfl⟩ hZ
  obtain ⟨_,hcross,hleft,_⟩ := s.outside_geometry ho x
  have hU : s.reducedLeft x = 0 := h.2
  rcases Set.mem_insert_iff.mp hZ with hZ|⟨⟨u,v⟩,hR,e⟩
  · have hx : x = 0 := congrArg Prod.fst (Option.some.inj hZ)
    exact hleft (hx ▸ hU)
  · have hx : u = x := congrArg Prod.fst (Option.some.inj e)
    have hV : s.reducedRight u = 0 := hR.2
    exact (hcross.resolve_left (fun h => h hU)) (hx ▸ hV)

/-- Any automorphism fixing the twist scalar preserves the whole forbidden
locus. In particular the unramified involution preserves this set. -/
theorem goodForbidden_map (s : PairSeed) (d : k) (σ : k ≃+* k) (hd : σ d = d)
    (q : Option (k × k)) (hq : q ∈ s.goodForbidden d) :
    q.map (fun z => (σ z.1,σ z.2)) ∈ s.goodForbidden d := by
  rcases Set.mem_insert_iff.mp hq with rfl|⟨⟨x,y⟩,h,rfl⟩
  · simpa only [Option.map_some,map_zero] using s.goodForbidden_zero d
  · apply Set.mem_insert_of_mem
    refine ⟨(σ x,σ y),⟨?_,?_⟩,rfl⟩
    · have e := congrArg σ.toRingHom h.1
      simp only [map_pow,map_mul,map_curveF] at e
      change (σ y)^2 = σ d * curveF (σ x) at e
      rwa [hd] at e
    · have e := congrArg σ.toRingHom h.2
      simp only [s.map_modelU,map_zero] at e
      exact e

/-- Reduction of a point on either actual source graph. In applications
`R` is the valuation ring in the algebraic closure, or in a finite
extension containing the coordinates. Both graphs have the same
specialization condition for either ordinate sign. -/
theorem reducedSource_of_lift (s : PairSeed) (right : Bool)
    {R K : Type*} [CommRing R] [Field K] [Algebra ℚ K]
    (i : R →+* K) (hi : Function.Injective i) (red : R →+* k) (d x y : R)
    (hx : QPoly.eval (i x) (s.source right).U = 0)
    (hy : (i y)^2 = i d*curveF (i x)) : (red x,red y) ∈ s.reducedSource right (red d) := by
  refine ⟨?_,s.model_abscissa_specializes right i hi red x hx⟩
  have h : y^2 = d*curveF x := hi (by simpa only [map_pow,map_mul,map_curveF] using hy)
  simpa only [map_pow,map_mul,map_curveF] using congrArg red h

/-- The finite points of either source reduce on the affine chart. This
constructs their integral lifts, rather than taking affine reduction of
the sources as a hypothesis. -/
theorem reducedSource_integral (s : PairSeed) {p : ℕ} [Fact p.Prime]
    (ho : ¬ p ∣ s.supportProduct) (right : Bool)
    {K : Type*} [Field K] [Algebra ℚ K] [Algebra ℤ_[p] K]
    (red : integralClosure ℤ_[p] K →+* k) (d : ℤ_[p]) (x y : K)
    (hx : QPoly.eval x (s.source right).U = 0)
    (hy : y^2 = algebraMap ℤ_[p] K d*curveF x) :
    ∃ a b : integralClosure ℤ_[p] K, (a : K) = x ∧ (b : K) = y ∧
      (red a,red b) ∈ s.reducedSource right (red (algebraMap ℤ_[p] _ d)) := by
  let a : integralClosure ℤ_[p] K := ⟨x,s.model_abscissa_integral ho right x hx⟩
  let b : integralClosure ℤ_[p] K := ⟨y,model_ordinate_integral d a.2 hy⟩
  exact ⟨a,b,rfl,rfl,s.reducedSource_of_lift right (algebraMap _ K) Subtype.coe_injective
    red (algebraMap ℤ_[p] _ d) a b hx hy⟩

end PairSeed

#print axioms PairSeed.model_uv
#print axioms PairSeed.model_abscissa_integral
#print axioms PairSeed.model_abscissa_specializes
#print axioms curve_chart_change
#print axioms curve_glue
#print axioms curve_infinity_conditions
#print axioms PairSeed.good_infinity_conditions
#print axioms good_fibre_domain
#print axioms model_ordinate_integral
#print axioms PairSeed.goodForbidden_finite
#print axioms PairSeed.goodForbidden_left
#print axioms PairSeed.goodForbidden_map
#print axioms PairSeed.reducedSource_integral
end
end Seven.Tower.Pairing
