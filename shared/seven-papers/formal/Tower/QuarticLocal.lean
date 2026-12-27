import Tower.QuarticLocalFactor
import Tower.NormPlacesBranches
import Tower.NormCurveStep
import Mathlib.RingTheory.Polynomial.UniqueFactorization

open NumberField
namespace Seven.Tower.Norm
open Seven.Descent Seven.Descent.Global Seven.Tower.Jacobian Seven.Tower.Uniform
open Seven.Tower.Primes Polynomial UniqueFactorizationMonoid
noncomputable section
attribute [local instance] Primes.Data.normNumberField
local instance {p : ℕ} [Fact p.Prime] : DecidableEq ℚ_[p] := Classical.decEq _

namespace QuarticLocal

/-- Degree-one completion comparison. This is the field comparison used
by the local chart. -/
def DegreeOne (D : Data) : Prop :=
  ∀ n (w : FinitePlace (D.K n)) (p : ℕ) [Fact p.Prime], overPrime w p →
    (Data.primeZ p).ramificationIdxIn (𝓞 (D.K n)) = 1 → D.residue n p = 1 →
    Nonempty (ℚ_[p] ≃+* placeField D n (.inr w))

theorem stepCharacter (D : Data) (n : ℕ) (g : D.Gamma n) :
    D.stepSign n g = RationalSites.character (D.radicand n) g.val :=
  (RationalSites.root_independent (D.sq_radical n) g.val).symm

/-- Compute the connecting cocycles in the actual geometric Picard group. -/
def geometry (D : Data) (n : ℕ) (w : FinitePlace (D.K n)) (t : ℤ)
    (s : placeGal D n (.inr w))
    (hs : D.stepSign n (placeRestrict D n (.inr w) s) = true)
    (half : ∀ x : Pic (placeClosure D n (.inr w)), ∃ y, y+y = x) :
    Geometric (finiteLocal D n t w).q := by
  let action : placeGal D n (.inr w) → Pic (placeClosure D n (.inr w)) →+
      Pic (placeClosure D n (.inr w)) := (actual D n t).localAct (.inr w)
  have hχ (g g' : placeGal D n (.inr w)) :
      D.stepSign n (placeRestrict D n (.inr w) (g*g')) =
        (D.stepSign n (placeRestrict D n (.inr w) g) ^^
          D.stepSign n (placeRestrict D n (.inr w) g')) := by
    rw [stepCharacter,placeRestrict_mul,Subgroup.coe_mul,RationalSites.character_mul,
      ← stepCharacter,← stepCharacter]
  exact Coeff.geometry action (fun g => D.stepSign n (placeRestrict D n (.inr w) g))
    (actual_local_law t (.inr w)) (actual_local_one t (.inr w)) hχ s hs half

theorem right_action (D : Data) (n : ℕ) (w : FinitePlace (D.K n)) (t r : ℤ)
    (ht : t ≠ 0) (hr : r ≠ 0) (step : D.radicand n = r)
    (g : placeGal D n (.inr w)) :
    (if D.stepSign n (placeRestrict D n (.inr w) g) then -(actual D n t).localAct (.inr w) g
      else (actual D n t).localAct (.inr w) g) = (actual D n (t*r : ℤ)).localAct (.inr w) g := by
  have hs := stepCharacter D n (placeRestrict D n (.inr w) g)
  rw [step] at hs
  let a := (placeRestrict D n (.inr w) g).val
  change (if D.stepSign n (placeRestrict D n (.inr w) g) then
      -Coeff.signedAct (placeAction D n (.inr w)) (fun _ => RationalSites.character t a) g
      else Coeff.signedAct (placeAction D n (.inr w)) (fun _ => RationalSites.character t a) g) =
    Coeff.signedAct (placeAction D n (.inr w)) (fun _ => RationalSites.character (↑(t*r : ℤ)) a) g
  rw [hs,Int.cast_mul,character_product (Int.cast_ne_zero.mpr ht) (Int.cast_ne_zero.mpr hr)]
  cases RationalSites.character (t : ℚ) a <;> cases RationalSites.character (r : ℚ) a <;>
    simp [Coeff.signedAct]

/-- Standard odd-degree descent on the two point groups. The index fields
are the odd-local dimension formula with its polynomial factor count. -/
structure Charts {L : Local} (E : Geometric L.q) (p : ℕ) [Fact p.Prime]
    {M : Type} [Field M] (θ : M) (t r : ℤ) where
  k : L.A →+ Additive (Sq M)
  l : L.B →+ Additive (Sq M)
  compare : ∀ x y, k x = l y ↔ E.coincide x y
  kerL : k.ker = (twice L.A).range
  kerR : l.ker = (twice L.B).range
  indexL : (twice L.A).range.index =
    2 ^ ((normalizedFactors (monicQuintic .J (t : ℚ_[p]))).card - 1)
  indexR : (twice L.B).range.index =
    2 ^ ((normalizedFactors (monicQuintic .J ((t*r : ℤ) : ℚ_[p]))).card - 1)
  branchL : Additive.ofMul (cl (-(t : M)*θ)) ∈ k.range
  branchR : Additive.ofMul (cl (-((t*r : ℤ) : M)*θ)) ∈ l.range

/-- The geometric doubling theorem and the standard Kummer chart, applied
over any odd degree-one completion with a specified quartic factor.
All factor and separability checks are supplied at the application. -/
structure KummerTheory : Prop where
  halves : ∀ (D : Data) n (w : FinitePlace (D.K n))
    (x : Pic (placeClosure D n (.inr w))), ∃ y, y+y = x
  chart : ∀ (D : Data) n (w : FinitePlace (D.K n)) (p : ℕ) [Fact p.Prime],
    (ℚ_[p] ≃+* placeField D n (.inr w)) → p ≠ 2 →
    ∀ (t r : ℤ), D.radicand n = r → t ≠ 0 → r ≠ 0 →
    ∀ (s : placeGal D n (.inr w))
      (hs : D.stepSign n (placeRestrict D n (.inr w) s) = true),
    ∀ (M : Type) [Field M] [Algebra ℚ_[p] M] (θ : M),
    θ ≠ 0 → (∀ d : ℤ, d ≠ 0 → minpoly ℚ_[p] ((d : M)*θ) = monicQuartic .J (C (d : ℚ_[p])) X) →
    Module.finrank ℚ_[p] M = 4 →
    (monicQuintic .J (t : ℚ_[p])).Separable →
    (monicQuintic .J ((t*r : ℤ) : ℚ_[p])).Separable →
    Nonempty (Charts (geometry D n w t s hs (halves D n w)) p θ t r)

private theorem quintic_separable {p : ℕ} [Fact p.Prime] (d : ℤ) (hd : d ≠ 0) :
    (monicQuintic .J (d : ℚ_[p])).Separable := by
  apply monic_separable_of
  exact mul_ne_zero (Nat.cast_ne_zero.mpr (by decide)) (pow_ne_zero _ (Int.cast_ne_zero.mpr hd))

private theorem factor_count {p : ℕ} [Fact p.Prime] (h : Prime (p : O .J))
    (T : CompletionTensor p (factor h).place.embed) (d : ℤ) (hd : d ≠ 0) :
    (normalizedFactors (monicQuintic .J (d : ℚ_[p]))).card = 2 := by
  have H := scaled_irreducible h T d hd
  rw [monicQuintic,normalizedFactors_mul X_ne_zero H.ne_zero,
    normalizedFactors_irreducible irreducible_X,normalizedFactors_irreducible H]
  rfl

end QuarticLocal

/-- Construct all nonsplit inert quartic comparisons from the actual
arithmetic and the standard completion and descent theorems. -/
def QuarticRules.ofStandard (D : Data) (completion : CompletionDecompositionTheorem)
    (degreeOne : QuarticLocal.DegreeOne D) (standard : QuarticLocal.KummerTheory) :
    QuarticRules D where
  compare n w p _ odd above e f inert good t r step ht hr other := by
    classical
    let T := QuarticLocal.completionTensor inert completion
    let B := QuarticLocal.scaledBasis inert T 1 one_ne_zero
    have rank : Module.finrank ℚ_[p] (QuarticLocal.F inert) = 4 :=
      B.finrank.trans (QuarticLocal.scaledBasis_dim inert T 1 one_ne_zero)
    let ρ := Classical.choice (degreeOne n w p above e f)
    let s := other.choose
    let hs := other.choose_spec
    let E := QuarticLocal.geometry D n w t s hs (standard.halves D n w)
    have htr : t*r ≠ 0 := mul_ne_zero ht hr
    let X := Classical.choice (standard.chart D n w p ρ odd t r step ht hr s hs
      (QuarticLocal.F inert) (QuarticLocal.root inert) (QuarticLocal.root_ne_zero inert)
      (QuarticLocal.scaled_minpoly inert T) rank (QuarticLocal.quintic_separable t ht)
      (QuarticLocal.quintic_separable (t*r) htr))
    let a := fun x => (E.halves (E.ι ((finiteLocal D n t w).q.i x))).choose
    let b := fun y => (E.halves (E.ι ((finiteLocal D n t w).q.j y))).choose
    have ha (x) : a x + a x = E.ι ((finiteLocal D n t w).q.i x) :=
      (E.halves _).choose_spec
    have hb (y) : b y + b y = E.ι ((finiteLocal D n t w).q.j y) :=
      (E.halves _).choose_spec
    exact {
      E := E
      F := QuarticLocal.F inert
      field := inferInstance
      char0 := inferInstance
      theta := QuarticLocal.root inert
      k := X.k
      l := X.l
      a := a
      b := b
      ha := ha
      hb := hb
      classes x y := (X.compare x y).trans (E.coincide_of_halves x y _ _ (ha x) (hb y))
      kerL := X.kerL
      kerR := X.kerR
      indexL := by rw [X.indexL,QuarticLocal.factor_count inert T t ht]; rfl
      indexR := by rw [X.indexR,QuarticLocal.factor_count inert T (t*r) htr]; rfl
      branchL := X.branchL
      branchR := X.branchR
      theta_ne := QuarticLocal.root_ne_zero inert
      unitSquare := QuarticLocal.unitSquare inert odd
      valuation := QuarticLocal.valuation inert
      valuation_mul := QuarticLocal.valuation_mul inert
      valuation_theta := QuarticLocal.valuation_root inert good
      valuation_int := QuarticLocal.valuation_int inert }

#print axioms QuarticLocal.right_action
#print axioms QuarticRules.ofStandard

end
end Seven.Tower.Norm
