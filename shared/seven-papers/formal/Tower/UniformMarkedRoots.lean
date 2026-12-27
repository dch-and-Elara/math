import Tower.UniformSystemCompletion
import Mathlib.RingTheory.Trace.Basic
import Mathlib.LinearAlgebra.Charpoly.ToMatrix

namespace Seven.Tower.Uniform
open Seven.Descent Seven.Descent.Global Seven.Tower.FixedField
open Polynomial Algebra
open scoped TensorProduct
noncomputable section

section Multiplication
variable (k : Type*) [Field k]
variable {L M : Type*} [CommRing L] [CommRing M] [Algebra k L] [Algebra k M]
variable [FiniteDimensional k L] [FiniteDimensional k M]

def multiplicationPolynomial (x : L) : k[X] := (Algebra.lmul k L x).charpoly

theorem multiplicationPolynomial_equiv (e : L ≃ₐ[k] M) (x : L) :
    multiplicationPolynomial k (e x) = multiplicationPolynomial k x := by
  unfold multiplicationPolynomial
  have h : e.toLinearEquiv.conj (Algebra.lmul k L x) = Algebra.lmul k M (e x) := by
    ext y
    change e (x * e.symm y) = e x * y
    rw [map_mul,e.apply_symm_apply]
  rw [← h,LinearEquiv.charpoly_conj]

theorem multiplicationPolynomial_prod (x : L × M) :
    multiplicationPolynomial k x = multiplicationPolynomial k x.1 * multiplicationPolynomial k x.2 := by
  unfold multiplicationPolynomial
  have h : (Algebra.lmul k (L × M) x : L × M →ₗ[k] L × M) =
      (Algebra.lmul k L x.1).prodMap (Algebra.lmul k M x.2) := by
    ext <;> rfl
  rw [h,LinearMap.charpoly_prodMap]

theorem multiplicationPolynomial_baseChange (A : Type*) [Field A] [Algebra k A]
    (x : L) :
    multiplicationPolynomial A ((1:A) ⊗ₜ[k] x) = (multiplicationPolynomial k x).map (algebraMap k A) := by
  rw [multiplicationPolynomial,multiplicationPolynomial,← Algebra.baseChange_lmul,LinearMap.charpoly_baseChange]

end Multiplication

section Quadratic
variable {k L : Type*} [Field k] [Field L] [CharZero k] [Algebra k L]
  [Algebra.IsQuadraticExtension k L]

open Classical in
theorem quadratic_aut_pair (σ : L ≃ₐ[k] L) (ne : σ ≠ 1) :
    (Finset.univ : Finset (L ≃ₐ[k] L)) = {1, σ} := by
  have hcard : Fintype.card (L ≃ₐ[k] L) = 2 := by
    rw [Fintype.card_eq_nat_card,IsGalois.card_aut_eq_finrank k L,IsQuadraticExtension.finrank_eq_two k L]
  exact (Finset.eq_univ_of_card {1,σ} (by rw [hcard]; simp [ne.symm])).symm

theorem quadratic_aut_involutive (σ : L ≃ₐ[k] L) (ne : σ ≠ 1) : Function.Involutive σ := by
  classical
  have mem : σ*σ ∈ ({1,σ} : Finset (L ≃ₐ[k] L)) := quadratic_aut_pair σ ne ▸ Finset.mem_univ _
  have cases : σ*σ = 1 ∨ σ*σ = σ := by simpa using mem
  have h : σ*σ = 1 := cases.resolve_right (fun e => ne (mul_left_cancel (e.trans (mul_one σ).symm)))
  intro z
  exact congrArg (fun e : L ≃ₐ[k] L => e z) h

/-- The two roots of the multiplication characteristic polynomial in
a quadratic field are the element and its nontrivial conjugate. -/
theorem quadratic_multiplicationPolynomial (σ : L ≃ₐ[k] L) (ne : σ ≠ 1) (x : L) :
    (multiplicationPolynomial k x).map (algebraMap k L) = (X - C x)*(X - C (σ x)) := by
  classical
  let b := Module.finBasisOfFinrankEq k L (IsQuadraticExtension.finrank_eq_two k L)
  have hpoly : multiplicationPolynomial k x =
      X^2 - C (Algebra.trace k L x)*X + C (Algebra.norm k x) := by
    rw [multiplicationPolynomial,← LinearMap.charpoly_toMatrix _ b,Matrix.charpoly_fin_two]
    change X^2 - C (Matrix.trace (Algebra.leftMulMatrix b x))*X + C (Matrix.det (Algebra.leftMulMatrix b x)) = _
    rw [← Algebra.trace_eq_matrix_trace b,← Algebra.norm_eq_matrix_det b]
  have ht : algebraMap k L (Algebra.trace k L x) = x + σ x := by
    rw [trace_eq_sum_automorphisms,quadratic_aut_pair σ ne,
      Finset.sum_insert (by simpa using ne.symm),Finset.sum_singleton]
    rfl
  have hn : algebraMap k L (Algebra.norm k x) = x * σ x := by
    rw [Algebra.norm_eq_prod_automorphisms,quadratic_aut_pair σ ne,
      Finset.prod_insert (by simpa using ne.symm),Finset.prod_singleton]
    rfl
  simp only [hpoly,Polynomial.map_add,Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_pow,
    map_X,map_C,ht,hn,map_add,map_mul]
  ring

end Quadratic

section ScalarTransport
variable {a : Side} {p : ℕ} [Fact p.Prime] (Q R : FreshFactor a p)

local instance : Algebra ℤ_[p] Q.place.Ring := Q.integerAlgebra
local instance : Algebra ℤ_[p] R.place.Ring := R.integerAlgebra
local instance : Algebra ℚ_[p] Q.place.L := Q.fieldAlgebra
local instance : Algebra ℚ_[p] R.place.L := R.fieldAlgebra

theorem FreshFactor.uniformizer_ideal : completionIdeal Q.place =
    Ideal.span {algebraMap ℤ_[p] Q.place.Ring (p:ℤ_[p])} := by
  rw [map_natCast,completionIdeal_span,Ideal.span_singleton_eq_span_singleton]
  exact IsDiscreteValuationRing.associated_of_irreducible _ (completionGenerator Q.place) Q.uniformizer

theorem FreshFactor.padic_complete : IsAdicComplete
    (Ideal.span {algebraMap ℤ_[p] Q.place.Ring (p:ℤ_[p])}) Q.place.Ring := by
  rw [← Q.uniformizer_ideal]
  exact AdicCompletion.isAdicComplete_self (ideal Q.place.g) (ideal Q.place.g).fg_of_isNoetherianRing

/-- Extend an identification of the integers to the actual fraction
fields. Scalar compatibility follows from the embeddings used in the
finite-quotient construction of the completions. -/
def FreshFactor.fractionEquiv (e : Q.place.Ring ≃ₐ[ℤ_[p]] R.place.Ring) : Q.place.L ≃ₐ[ℚ_[p]] R.place.L := by
  let φ : Q.place.L ≃+* R.place.L := IsFractionRing.ringEquivOfRingEquiv e.toRingEquiv
  refine AlgEquiv.ofCommutes φ ?_
  have h : φ.toRingHom.comp (algebraMap ℚ_[p] Q.place.L) = algebraMap ℚ_[p] R.place.L := by
    apply IsFractionRing.ringHom_ext (A := ℤ_[p])
    intro x
    change φ (algebraMap ℚ_[p] Q.place.L (algebraMap ℤ_[p] ℚ_[p] x)) = _
    rw [← Q.scalar_fraction]
    rw [IsFractionRing.ringEquivOfRingEquiv_algebraMap]
    change algebraMap R.place.Ring R.place.L (e (algebraMap ℤ_[p] Q.place.Ring x)) = _
    rw [e.commutes,R.scalar_fraction]
  exact RingHom.congr_fun h

theorem FreshFactor.fractionEquiv_apply_int (e : Q.place.Ring ≃ₐ[ℤ_[p]] R.place.Ring) (x : Q.place.Ring) :
    Q.fractionEquiv R e (algebraMap Q.place.Ring Q.place.L x) = algebraMap R.place.Ring R.place.L (e x) :=
  IsFractionRing.ringEquivOfRingEquiv_algebraMap (K := Q.place.L) (L := R.place.L) e.toRingEquiv x

theorem FreshFactor.fractionAut_ne_one (σ : Q.place.Ring ≃ₐ[ℤ_[p]] Q.place.Ring) (h : σ ≠ 1) :
    Q.fractionEquiv Q σ ≠ 1 := by
  intro e
  apply h
  apply AlgEquiv.ext
  intro x
  apply IsFractionRing.injective Q.place.Ring Q.place.L
  rw [← Q.fractionEquiv_apply_int Q σ x,e]
  rfl

/-- This is the ring-of-integers part of the classification of the
unramified quadratic extensions. No polynomial is specified. -/
structure UnramifiedQuadraticIntegers where
  frobenius : Q.place.Ring ≃ₐ[ℤ_[p]] Q.place.Ring
  nontrivial : frobenius ≠ 1
  identify : R.place.Ring ≃ₐ[ℤ_[p]] Q.place.Ring

end ScalarTransport

section GlobalQuartic
theorem theta_multiplicationPolynomial (a : Side) :
    multiplicationPolynomial ℚ (theta a) = monicQuartic a (1:ℚ[X]) X := by
  have h := monic_factor_minpoly a 1 one_ne_zero
  rw [Rat.cast_one,one_mul,map_one] at h
  rw [← h]
  unfold multiplicationPolynomial
  apply eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic (IsIntegral.of_finite ℚ (theta a)))
    (LinearMap.charpoly_monic _) (minpoly.dvd _ _ (Algebra.aeval_self_charpoly_lmul (theta a)))
  rw [LinearMap.charpoly_natDegree,degree]
  simpa only [Rat.cast_one,one_mul] using (scaled_theta_degree a 1 one_ne_zero).ge

variable {a : Side} (p : ℕ) [Fact p.Prime] {L : Type} [CommRing L] [Algebra ℚ_[p] L]
  [FiniteDimensional ℚ_[p] L]

theorem CompletionTensor.quartic_multiplicationPolynomial (value : K a → L) (D : CompletionTensor p value) :
    multiplicationPolynomial ℚ_[p] (value (theta a)) = monicQuartic a (1:ℚ_[p][X]) X := by
  rw [← D.restrict,multiplicationPolynomial_equiv,multiplicationPolynomial_baseChange,theta_multiplicationPolynomial]
  change (mapRingHom (algebraMap ℚ ℚ_[p])) (monicQuartic a (1:ℚ[X]) X) = _
  rw [monicQuartic_map,map_one,coe_mapRingHom,map_X]

end GlobalQuartic

section IntegralQuartic
variable {p : ℕ} [Fact p.Prime] (Q R : FreshFactor .B p)

local instance : Algebra ℤ_[p] Q.place.Ring := Q.integerAlgebra
local instance : Algebra ℤ_[p] R.place.Ring := R.integerAlgebra
local instance : Algebra ℚ_[p] Q.place.L := Q.fieldAlgebra
local instance : Algebra ℚ_[p] R.place.L := R.fieldAlgebra

theorem UnramifiedQuadraticIntegers.involutive (U : UnramifiedQuadraticIntegers Q R)
    (deg : Module.finrank ℚ_[p] Q.place.L = 2) : Function.Involutive U.frobenius := by
  let _ : Algebra.IsQuadraticExtension ℚ_[p] Q.place.L := ⟨deg⟩
  let σ := Q.fractionEquiv Q U.frobenius
  have h := quadratic_aut_involutive σ (Q.fractionAut_ne_one U.frobenius U.nontrivial)
  intro x
  apply IsFractionRing.injective Q.place.Ring Q.place.L
  rw [← Q.fractionEquiv_apply_int Q,← Q.fractionEquiv_apply_int Q]
  exact h _

/-- The two multiplication operators are the components of the
base-changed global multiplication by theta. Their characteristic
polynomials yield the four integral roots in one quadratic ring. -/
theorem UnramifiedQuadraticIntegers.quartic (U : UnramifiedQuadraticIntegers Q R)
    (degQ : Module.finrank ℚ_[p] Q.place.L = 2) (degR : Module.finrank ℚ_[p] R.place.L = 2)
    (D : CompletionTensor p (fun x : K .B => (Q.place.embed x,R.place.embed x))) :
    let x := intoRing Q.place thetaB
    let y := U.identify (intoRing R.place thetaB)
    monicQuartic .B (1:Q.place.Ring[X]) X = (X-C x)*(X-C (U.frobenius x))*((X-C y)*(X-C (U.frobenius y))) := by
  let _ : Algebra.IsQuadraticExtension ℚ_[p] Q.place.L := ⟨degQ⟩
  let _ : Algebra.IsQuadraticExtension ℚ_[p] R.place.L := ⟨degR⟩
  let σ := Q.fractionEquiv Q U.frobenius
  let τ := R.fractionEquiv Q U.identify
  let x := intoRing Q.place thetaB
  let y := U.identify (intoRing R.place thetaB)
  let j := algebraMap Q.place.Ring Q.place.L
  let e := algebraMap ℚ_[p] Q.place.L
  have ht : (thetaB : K .B) = theta .B := thetaInt_val .B
  have ex : j x = Q.place.embed (theta .B) := by
    change Q.place.incl thetaB = _
    rw [← Place.embed_int,ht]
  have ey : j y = τ (R.place.embed (theta .B)) := by
    rw [← ht,Place.embed_int]
    exact (R.fractionEquiv_apply_int Q U.identify (intoRing R.place thetaB)).symm
  have hx : j (U.frobenius x) = σ (j x) := (Q.fractionEquiv_apply_int Q U.frobenius x).symm
  have hy : j (U.frobenius y) = σ (j y) := (Q.fractionEquiv_apply_int Q U.frobenius y).symm
  have hpoly : multiplicationPolynomial ℚ_[p] (j x) * multiplicationPolynomial ℚ_[p] (j y) =
      monicQuartic .B (1:ℚ_[p][X]) X := by
    rw [ex,ey,multiplicationPolynomial_equiv,
      ← multiplicationPolynomial_prod ℚ_[p] (Q.place.embed (theta .B),R.place.embed (theta .B))]
    exact D.quartic_multiplicationPolynomial p _
  have hn := Q.fractionAut_ne_one U.frobenius U.nontrivial
  change monicQuartic .B (1:Q.place.Ring[X]) X =
    (X-C x)*(X-C (U.frobenius x))*((X-C y)*(X-C (U.frobenius y)))
  apply Polynomial.map_injective j (IsFractionRing.injective _ _)
  change (mapRingHom j) (monicQuartic .B 1 X) = _
  rw [monicQuartic_map,map_one,coe_mapRingHom,map_X]
  simp only [Polynomial.map_mul,Polynomial.map_sub,Polynomial.map_C,Polynomial.map_X,hx,hy]
  calc
    monicQuartic .B (1:Q.place.L[X]) X = (monicQuartic .B (1:ℚ_[p][X]) X).map e := by
      change _ = (mapRingHom e) (monicQuartic .B 1 X)
      rw [monicQuartic_map,map_one,coe_mapRingHom,map_X]
    _ = _ := by
      rw [← hpoly,Polynomial.map_mul,quadratic_multiplicationPolynomial σ hn,quadratic_multiplicationPolynomial σ hn]

end IntegralQuartic

section ActualRoots
variable {B : Built} (F : FullPrimeFamily B) {p : ℕ} (hp : F.family.D.good p) [Fact p.Prime]

local instance : Algebra ℤ_[p] (markedFactor F hp).place.Ring := (markedFactor F hp).integerAlgebra
local instance : Algebra ℤ_[p] (otherFactor F hp).place.Ring := (otherFactor F hp).integerAlgebra

/-- The general classification is applied only after verifying that
the two actual factors have degree two, common uniformizer p, and
residue degree two. -/
def UnramifiedQuadraticClassification : Prop :=
  ∀ {a : Side} {q : ℕ} [Fact q.Prime] (Q R : FreshFactor a q),
    (let _ := Q.fieldAlgebra; Module.finrank ℚ_[q] Q.place.L = 2) →
    (let _ := R.fieldAlgebra; Module.finrank ℚ_[q] R.place.L = 2) →
    Nat.card Q.k = q^2 → Nat.card R.k = q^2 → Nonempty (UnramifiedQuadraticIntegers Q R)

def PrimeNorms.markedRoots (N : PrimeNorms F hp)
    (U : UnramifiedQuadraticIntegers (markedFactor F hp) (otherFactor F hp)) : MarkedRoots F hp where
  σ := U.frobenius.toRingEquiv
  involution := U.involutive (markedFactor F hp) (otherFactor F hp) N.marked.rank
  identify := U.identify.toRingEquiv
  factors := by
    have h := U.quartic (markedFactor F hp) (otherFactor F hp) N.marked.rank N.other.rank N.split
    let x := intoRing (markedFactor F hp).place thetaB
    let y := U.identify (intoRing (otherFactor F hp).place thetaB)
    have e : monicQuartic .B (1:(markedFactor F hp).place.Ring[X]) X =
      (X-C x)*(X-C (U.frobenius x))*((X-C y)*(X-C (U.frobenius y))) := h
    have factor : (X-C x)*(X*(X-C (U.frobenius x))*((X-C y)*(X-C (U.frobenius y)))) =
        X * monicQuartic .B (C (1:(markedFactor F hp).place.Ring)) X := by
      rw [map_one,e]
      ac_rfl
    exact factor

end ActualRoots

section DistinctResidues
variable {R : Type} [CommRing R] {I : Ideal R} [I.IsMaximal]

theorem TraceFrame.distinct_residue_roots (T : TraceFrame I)
    (sep : (T.polynomial.map (Ideal.Quotient.mk I)).Separable) :
    let q := Ideal.Quotient.mk I
    List.Nodup [0,q T.marked,q (T.σ T.marked),q T.other,q (T.σ T.other)] := by
  let _ := Ideal.Quotient.field I
  let q := Ideal.Quotient.mk I
  let xs : List (R ⧸ I) := [0,q T.marked,q (T.σ T.marked),q T.other,q (T.σ T.other)]
  change xs.Nodup
  have eq : T.polynomial.map q = ((xs : Multiset (R ⧸ I)).map (fun z => X-C z)).prod := by
    simp [xs,TraceFrame.polynomial,OddCoordinates.otherQuad]
    ac_rfl
  have h := Polynomial.nodup_roots sep
  rw [eq,roots_multiset_prod_X_sub_C] at h
  exact Multiset.coe_nodup.mp h

end DistinctResidues

/-- Fill `SystemCompletionInput.roots` using the same family of norm
and tensor comparisons as the completed packet coordinates. -/
def FamilyNorms.markedRoots {B : Built} (F : FullPrimeFamily B) (N : FamilyNorms F)
    (classify : UnramifiedQuadraticClassification) (p : ℕ) (hp : F.family.D.good p) : MarkedRoots F hp := by
  let _ : Fact p.Prime := ⟨F.family.D.prime _ hp⟩
  let A := N p hp
  have ex := classify (markedFactor F hp) (otherFactor F hp) A.marked.rank A.other.rank
    (marked_factor_card F hp) (other_factor_card F hp)
  exact PrimeNorms.markedRoots F hp A (Classical.choice ex)

theorem MarkedRoots.distinctResidues {B : Built} (F : FullPrimeFamily B) {p : ℕ}
    (hp : F.family.D.good p) (A : MarkedRoots F hp) :
    let V := (markedFactor F hp).place
    let r := intoRing V thetaB
    let c := A.identify (intoRing (otherFactor F hp).place thetaB)
    let q := Ideal.Quotient.mk (completionIdeal V)
    List.Nodup [0,q r,q (A.σ r),q c,q (A.σ c)] := by
  dsimp only
  let _ : Fact p.Prime := ⟨F.family.D.prime _ hp⟩
  let _ := completionIdeal_maximal (markedCompletionPlace F hp)
  let c := A.identify (intoRing (otherFactor F hp).place thetaB)
  exact (markedTraceFrame F hp A.σ A.involution c).distinct_residue_roots
    (markedTraceSeparable F hp A.σ A.involution c A.factors)

#print axioms PrimeNorms.markedRoots
#print axioms FamilyNorms.markedRoots
#print axioms MarkedRoots.distinctResidues
end
end Seven.Tower.Uniform
