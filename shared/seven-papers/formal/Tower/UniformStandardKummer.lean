import Tower.UniformCoordinateTransport
import Tower.UniformFreshIndex
import Tower.UniformStandardTwists

namespace Seven.Tower.Uniform
open Seven.Descent Seven.Descent.Global Seven.Tower.FixedField Seven.Tower.Primes
open Seven.Tower.Ambient Seven.Tower.RationalSites Seven.Tower.Curves
open Polynomial
noncomputable section
set_option maxHeartbeats 650000

section NormChart
variable {a : Side} {C : Norm.Coeff rational} {h : Compatible C} {d : ℤ}
  (E : Etale h a d) {p : ℕ} [Fact p.Prime] {M : Type} [CommGroup M]
  (m : ℕ) (N : M →* Sq ℚ_[p]) (res : Class a →* M)

/-- Local odd-degree descent before eliminating the rational-root
coordinate. The index is the odd-local multiplication-by-two formula
with the number of simple irreducible factors of the odd quintic. -/
structure LocalNormChart where
  chart : LocalH C (place ⟨p,.inr Fact.out⟩) ≃+ Additive (localNormKernel N)
  natural : ∀ x, (chart (localH (place ⟨p,.inr Fact.out⟩) h x)).toMul.val.2 = res (E.e x).toMul
  index : (twice (LocalPts C (place ⟨p,.inr Fact.out⟩))).range.index = 2^localDim a p

variable {E m N res}

def LocalNormChart.project (K : LocalNormChart E N res) (dim : localDim a p = m-1) :
    LocalEtaleKummer E (Fact.out : p.Prime) m res :=
  LocalEtaleKummer.ofNormKernel N K.chart K.natural (K.index.trans (congrArg (2^·) dim))

end NormChart

section ConjugateDivisor
variable {a : Side} {p : ℕ} [Fact p.Prime] (Q R : FreshFactor a p)
local instance : Algebra ℤ_[p] Q.place.Ring := Q.integerAlgebra
local instance : Algebra ℤ_[p] R.place.Ring := R.integerAlgebra
local instance : Algebra ℚ_[p] Q.place.L := Q.fieldAlgebra
local instance : Algebra ℚ_[p] R.place.L := R.fieldAlgebra

variable {C : Norm.Coeff rational} {h : Compatible C} {d : ℤ} {E : Etale h a d}

abbrev pairedRestriction := (sqMap Q.place.embed).prod (sqMap R.place.embed)

def pairedNorm : (Sq Q.place.L × Sq R.place.L) →* Sq ℚ_[p] :=
  (Q.squareNorm.comp (MonoidHom.fst _ _)) * (R.squareNorm.comp (MonoidHom.snd _ _))

/-- The norm of the Kummer value of an affine point over a quadratic
extension, written in a field containing both embeddings. Here the
divisor is the pushforward of the point minus infinity. The two
factors of the scalar from the monic coordinate change form a square. -/
def ConjugateDivisorFormula
    (A : LocalEtaleKummer E (Fact.out : p.Prime) 3 (pairedRestriction Q R)) : Prop :=
  ∀ (τ : R.place.L ≃ₐ[ℚ_[p]] Q.place.L) (σ : Q.place.L ≃ₐ[ℚ_[p]] Q.place.L),
    Module.finrank ℚ_[p] Q.place.L = 2 → σ ≠ 1 →
    let r := Q.place.embed (theta a)
    let c := τ (R.place.embed (theta a))
    ∀ x y : Q.place.L, y^2 = a.curve (d : Q.place.L) x →
      x ≠ 0 → y ≠ 0 → x-r ≠ 0 → x-σ r ≠ 0 → x-c ≠ 0 → x-σ c ≠ 0 →
      ∃ P, let z := (A.chart (connectLocal C (place ⟨p,.inr Fact.out⟩) P)).toMul
        z.1 = cl ((x-r)*(σ x-r)) ∧
        sqMap τ.toRingHom z.2 = cl ((x-c)*(σ x-c))

structure PairedNormChart (E : Etale h a d) (dim : localDim a p = 2) where
  full : LocalNormChart E (pairedNorm Q R) (pairedRestriction Q R)
  conjugate : ConjugateDivisorFormula Q R (full.project dim)

end ConjugateDivisor

/-- Stoll's local comparison for the two patterns of quartic étale
algebra. Each application requires the actual base-change isomorphism
and a separable monic odd-degree model. -/
structure FreshKummerTheorem (G : RationalTwistCharts) : Prop where
  inert : ∀ d (nd : d ≠ 0) p [Fact p.Prime] (Q : FreshFactor .J p),
    p ≠ 2 → (monicQuintic .J (d : ℚ_[p])).Separable →
    (let _ := Q.fieldAlgebra; CompletionTensor p Q.place.embed) →
    Nonempty (LocalNormChart (G.j d nd) Q.squareNorm (sqMap Q.place.embed))
  split : ∀ d (nd : d ≠ 0) p [Fact p.Prime] (Q R : FreshFactor .B p),
    p ≠ 2 → (monicQuintic .B (d : ℚ_[p])).Separable →
    (let _ := Q.fieldAlgebra; let _ := R.fieldAlgebra
      CompletionTensor p (fun x : K .B => (Q.place.embed x,R.place.embed x))) →
    ∀ dim : localDim .B p = 2, Nonempty (PairedNormChart Q R (G.b d nd) dim)

theorem twist_separable (a : Side) (d : ℤ) (nd : d ≠ 0) (p : ℕ) [Fact p.Prime] :
    (monicQuintic a (d : ℚ_[p])).Separable :=
  monic_separable_of a _ (mul_ne_zero (Nat.cast_ne_zero.mpr (by cases a <;> decide))
    (pow_ne_zero _ (Int.cast_ne_zero.mpr nd)))

section ActualTrace
variable {B : Built} (F : FullPrimeFamily B) {p : ℕ} (hp : F.family.D.good p) [Fact p.Prime]
local notation "Q" => markedFactor F hp
local notation "R" => otherFactor F hp
set_option quotPrecheck false in
local notation "V" => (markedFactor F hp).place
local instance : Algebra ℤ_[p] (Q).place.Ring := (Q).integerAlgebra
local instance : Algebra ℤ_[p] (R).place.Ring := (R).integerAlgebra
local instance : Algebra ℚ_[p] (Q).place.L := (Q).fieldAlgebra
local instance : Algebra ℚ_[p] (R).place.L := (R).fieldAlgebra

variable (N : PrimeNorms F hp)


theorem FreshFactor.coordinates_integral (a : Side) (P : FreshFactor a p) (odd : p ≠ 2)
    {π : P.place.Ring} (hπ : Irreducible π) (eq : π = p) (x : P.place.Ring) :
    (completionOddCoordinates P.place hπ).value x =
      P.coordEquiv odd (cl (algebraMap P.place.Ring P.place.L x)) := by
  subst π
  rfl

theorem marked_value (quad : UnramifiedQuadraticIntegers Q R) (x : (V).Ring) :
    ((PrimeNorms.markedRoots F hp N quad).frame F hp).T.coords.value x = (Q).coordEquiv (good_odd F hp) (cl (algebraMap (V).Ring (V).L x)) :=
  FreshFactor.coordinates_integral _ Q _ (markedTraceUniformizer F hp) (map_natCast (intoRing V) p) x

omit [Fact p.Prime] in
private theorem marked_theta :
    algebraMap (V).Ring (V).L (intoRing V thetaB) = (V).embed (theta .B) := by
  change (V).incl thetaB = _
  rw [← Place.embed_int]; exact congrArg (V).embed (thetaInt_val .B)

theorem marked_ramifiedRhs (quad : UnramifiedQuadraticIntegers Q R) (d k : ℤ) (hd : d = (p:ℤ)*k) (x : (V).Ring) :
    OddCoordinates.ramifiedRhs (π := ((PrimeNorms.markedRoots F hp N quad).frame F hp).T.π)
      ((PrimeNorms.markedRoots F hp N quad).frame F hp).T.σ ((PrimeNorms.markedRoots F hp N quad).frame F hp).T.marked ((PrimeNorms.markedRoots F hp N quad).frame F hp).T.other (k : (V).Ring) x =
        Side.B.curve (d : (V).Ring) x := by
  let T : TraceFrame (completionIdeal V) := ((PrimeNorms.markedRoots F hp N quad).frame F hp).T
  have hx : T.polynomial.eval x = (monicQuintic .B (1 : (V).Ring)).eval x :=
    congrArg (Polynomial.eval x) (PrimeNorms.markedRoots F hp N quad).factors
  have hpoly : T.polynomial.eval x = x * monicQuartic .B (1:(V).Ring) x := by
    rw [hx]
    simp [monicQuintic,monicQuartic]
  have hcurve : monicQuartic .B (1:(V).Ring) x = Side.B.quartic x := by
    simp [monicQuartic,Side.quartic]
  have hπ := ((PrimeNorms.markedRoots F hp N quad).frame F hp).uniformizer
  change T.π = (p : (V).Ring) at hπ
  change OddCoordinates.ramifiedRhs T.σ T.marked T.other (k:(V).Ring) x = _
  unfold OddCoordinates.ramifiedRhs
  rw [hπ,hd,Int.cast_mul,Int.cast_natCast]
  change _ = ((_ : (V).Ring) * _) * Side.B.quartic x
  have hev : T.polynomial.eval x =
      (x-T.marked)*(x*(x-T.σ T.marked)*(OddCoordinates.otherQuad T.σ T.other).eval x) := by
    change ((X-C T.marked)*(X*(X-C (T.σ T.marked))*(OddCoordinates.otherQuad T.σ T.other))).eval x = _
    simp only [eval_mul,eval_sub,eval_X,eval_C]
  rw [← hcurve]
  calc
    _ = ((p : (V).Ring) * (k : (V).Ring)) * T.polynomial.eval x := by rw [hev]; ac_rfl
    _ = _ := by rw [hpoly]; ac_rfl

theorem map_side_curve {S T : Type*} [CommRing S] [CommRing T] (f : S →+* T)
    (a : Side) (d x : S) : f (a.curve d x) = a.curve (f d) (f x) := by
  cases a <;> simp [Side.curve,Side.quartic,map_ofNat]

variable {C : Norm.Coeff rational} {h : Compatible C} {d : ℤ} {E : Etale h .B d}

/-- Take the rational branch from the same Kummer chart. The second
generator is evaluated by the quadratic closed-point formula, then
both components are normalized in the common completion. -/
theorem ConjugateDivisorFormula.framePoints
    {A : LocalEtaleKummer E (Fact.out : p.Prime) 3 (pairedRestriction Q R)}
    (P : ConjugateDivisorFormula Q R A) (quad : UnramifiedQuadraticIntegers Q R) :
    ((PrimeNorms.markedRoots F hp N quad).frame F hp).Points d (A.fresh (splitSquares F hp)).image := by
  let W := (PrimeNorms.markedRoots F hp N quad).frame F hp
  intro k hk
  let T : TraceFrame (completionIdeal V) := W.T
  let j := algebraMap (V).Ring (V).L
  let rt := T.marked
  let ca := T.other
  let σ := (Q).fractionEquiv Q quad.frobenius
  let τ := (R).fractionEquiv Q quad.identify
  let odd := good_odd F hp
  have hr : j rt = (V).embed (theta .B) := marked_theta F hp
  have hc : j ca = τ ((R).place.embed (theta .B)) := by
    have hi : (thetaB : K .B) = theta .B := thetaInt_val .B
    have hh : (R).place.embed (theta .B) =
        algebraMap (R).place.Ring (R).place.L (intoRing (R).place thetaB) :=
      (congrArg (R).place.embed hi.symm).trans (Place.embed_int (R).place thetaB)
    exact (((R).fractionEquiv_apply_int Q quad.identify (intoRing (R).place thetaB)).symm).trans (congrArg τ hh.symm)
  have hσ (x : (V).Ring) : j (T.σ x) = σ (j x) :=
    ((Q).fractionEquiv_apply_int Q quad.frobenius x).symm
  have hsc : T.π * (k : (V).Ring) = (d : (V).Ring) := by
    have e : T.π = (p : (V).Ring) := W.uniformizer
    rw [e,hk,Int.cast_mul,Int.cast_natCast]
  change T.coords.SplitEvaluation T.σ rt ca (k : (V).Ring) _
  have hv (x : (V).Ring) : T.coords.value x = (Q).coordEquiv odd (cl (j x)) :=
    marked_value F hp N quad x
  constructor
  · have hb := (A.fresh (splitSquares F hp)).branch
    let w := -(d : K .B)*theta .B
    change ((Q).coordEquiv odd (sqMap (V).embed (cl w)),
      (R).coordEquiv odd (sqMap (R).place.embed (cl w))) ∈ _ at hb
    change (T.coords.value (-(T.π*(k:(V).Ring))*rt),T.coords.value (-(T.π*(k:(V).Ring))*ca)) ∈ _
    rw [hsc,hv,hv]
    rw [← (R).coordEquiv_fractionEquiv Q quad.identify odd] at hb
    simp only [sqMap_cl] at hb
    change ((Q).coordEquiv odd (cl ((V).embed w)),(Q).coordEquiv odd (cl (τ ((R).place.embed w)))) ∈ (A.fresh (splitSquares F hp)).image at hb
    simpa only [w,map_mul,map_neg,map_intCast,hr,hc] using hb
  · intro x y he hx hy hx1 hx2 hx3 hx4
    have he' : (j y)^2 = Side.B.curve (d : (V).L) (j x) := by
      have hh : OddCoordinates.ramifiedRhs T.σ rt ca (k : (V).Ring) x = Side.B.curve (d : (V).Ring) x :=
        marked_ramifiedRhs F hp N quad d k hk x
      simpa only [map_pow,map_side_curve,map_intCast] using congrArg j (he.trans hh)
    have nj {z : (V).Ring} (hz : z ≠ 0) : j z ≠ 0 :=
      (map_ne_zero_iff j (IsFractionRing.injective _ _)).mpr hz
    have h1 : j x - (V).embed (theta .B) ≠ 0 := by rw [← hr,← map_sub]; exact nj hx1
    have h2 : j x - σ ((V).embed (theta .B)) ≠ 0 := by rw [← hr,← hσ,← map_sub]; exact nj hx2
    have h3 : j x - τ ((R).place.embed (theta .B)) ≠ 0 := by rw [← hc,← map_sub]; exact nj hx3
    have h4 : j x - σ (τ ((R).place.embed (theta .B))) ≠ 0 := by rw [← hc,← hσ,← map_sub]; exact nj hx4
    obtain ⟨pt,hq,hm⟩ := P τ σ N.marked.rank
      ((Q).fractionAut_ne_one quad.frobenius quad.nontrivial) (j x) (j y) he' (nj hx) (nj hy) h1 h2 h3 h4
    refine ⟨pt,?_⟩
    let z := (A.chart (connectLocal C (place ⟨p,.inr Fact.out⟩) pt)).toMul
    change Additive.ofMul ((Q).coordEquiv odd z.1,(R).coordEquiv odd z.2) =
      Additive.ofMul (T.coords.value ((x-rt)*(T.σ x-rt)),T.coords.value ((x-ca)*(T.σ x-ca)))
    apply congrArg Additive.ofMul
    change z.1 = _ at hq
    change sqMap τ.toRingHom z.2 = _ at hm
    rw [hv,hv,← (R).coordEquiv_fractionEquiv Q quad.identify odd,hq,hm]
    simp only [map_mul,map_sub,hr,hc,hσ]

end ActualTrace
end
end Seven.Tower.Uniform








