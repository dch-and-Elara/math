import Tower.NormPlacesFields

open NumberField
namespace Seven.Tower.Norm
open Primes Jacobian Seven.Descent Seven.Descent.Global
noncomputable section
attribute [local instance] Primes.Data.normNumberField

/-- Reduction of the lower and upper point groups to one geometric
special fibre. `Fibre` supplies geometric two-torsion coordinates on
the unnumbered branch roots. -/
structure ReductionComparison (L : Local) (p f : ℕ) [Fact p.Prime] where
  C : Type
  group : AddCommGroup C
  finite : Finite C
  fibre : Fibre C p f
  lower : L.A →+ C
  upper : L.U →+ fibre.J
  onto : Function.Surjective lower
  res : ∀ x, upper (L.q.i x) = fibre.ι (lower x)
  formal : ∀ a, lower a = 0 → ∃ b, b+b = a
  lang : ∀ z, ∃ y, fibre.φ^[f] (fibre.φ^[f] y) - y = z

attribute [instance] ReductionComparison.group ReductionComparison.finite

namespace ReductionComparison
variable {L : Local} {p f : ℕ} [Fact p.Prime] (R : ReductionComparison L p f)

private def rangeChart : R.C ≃+ R.fibre.ι.range :=
  AddEquiv.ofBijective (R.fibre.ι.codRestrict R.fibre.ι.range (fun x => ⟨x,rfl⟩))
    ⟨fun _ _ h => R.fibre.inj (congrArg Subtype.val h),
      fun ⟨x,h⟩ => by obtain ⟨y,rfl⟩ := h; exact ⟨y,rfl⟩⟩

theorem ramified_good (inertia : ∀ y, R.upper (L.q.σ y) = R.upper y)
    (rational : ∀ y, R.fibre.φ^[f] (R.upper y) = R.upper y) : L.Good p f := by
  let u : L.U →+ R.C := by
    exact R.rangeChart.symm.toAddMonoidHom.comp
      (R.upper.codRestrict _ (fun y => (R.fibre.descent _).mpr (rational y)))
  have hu (y) : R.fibre.ι (u y) = R.upper y := by
    exact congrArg Subtype.val (R.rangeChart.apply_symm_apply ⟨R.upper y,_⟩)
  refine ⟨R.C,R.group,R.finite,R.lower,u,R.onto,?_,?_,R.formal,‹Fact p.Prime›,⟨R.fibre⟩⟩
  · intro x
    exact R.fibre.inj ((hu _).trans (R.res x))
  · intro y
    apply R.fibre.inj
    rw [hu,hu,inertia]

private def iterateHom {J : Type} [AddCommGroup J] (φ : J →+ J) : ℕ → J →+ J
  | 0 => AddMonoidHom.id _
  | k+1 => φ.comp (iterateHom φ k)

private theorem iterateHom_apply {J : Type} [AddCommGroup J] (φ : J →+ J) (k : ℕ) (x : J) :
    iterateHom φ k x = φ^[k] x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact congrArg φ ih

theorem unramified_outside (frob : ∀ y, R.upper (L.q.σ y) = R.fibre.φ^[f] (R.upper y))
    (onto : ∀ z, R.fibre.φ^[f] (R.fibre.φ^[f] z) = z → z ∈ R.upper.range) : L.Outside := by
  let F : R.fibre.J →+ R.fibre.J := iterateHom R.fibre.φ f
  have hF (x) : F x = R.fibre.φ^[f] x := iterateHom_apply _ _ _
  let a := R.fibre.ι.comp R.lower
  refine .inr (.inl ⟨R.fibre.J,_,F,a,R.upper,?_,?_,?_,?_,?_⟩)
  · simpa only [hF] using R.lang
  · intro x
    rw [hF]
    exact (R.fibre.descent _).mp ⟨R.lower x,rfl⟩
  · simpa only [hF] using onto
  · intro y
    change R.fibre.ι (R.lower (L.q.n y)) = R.upper y + F (R.upper y)
    rw [← R.res,L.q.tr,map_add,frob,hF]
  · intro x h
    exact R.formal x (R.fibre.inj (h.trans (map_zero _).symm))

end ReductionComparison

def StepUnramified {D : Data} (C : FiniteCompletions D) (n : ℕ) (w : FinitePlace (D.K n)) : Prop :=
  ∀ g ∈ C.inertia n w, D.stepSign n (placeRestrict D n (.inr w) g) = false

def StepRamified {D : Data} (C : FiniteCompletions D) (n : ℕ) (w : FinitePlace (D.K n)) : Prop :=
  ∃ g ∈ C.inertia n w, D.stepSign n (placeRestrict D n (.inr w) g) = true

/-- Smooth odd-degree reduction and its point maps after a quadratic
extension. The same interface takes any integral twist with separable
monic reduction, including places outside the archive. -/
structure GoodReductionRules (D : Data) (C : FiniteCompletions D) where
  comparison : ∀ n (w : FinitePlace (D.K n)) (p : ℕ) [Fact p.Prime], p ≠ 2 → overPrime w p →
    ∀ t : ℤ, (monicQuintic .J (t : ZMod p)).Separable →
    ReductionComparison (finiteLocal D n t w) p (D.residue n p)
  ramified : ∀ n (w : FinitePlace (D.K n)) (p : ℕ) [Fact p.Prime]
    (odd : p ≠ 2) (above : overPrime w p) (t : ℤ) (sep : (monicQuintic .J (t : ZMod p)).Separable),
    StepRamified C n w → let R := comparison n w p odd above t sep
    (∀ y, R.upper ((finiteLocal D n t w).q.σ y) = R.upper y) ∧
      (∀ y, R.fibre.φ^[D.residue n p] (R.upper y) = R.upper y)
  unramified : ∀ n (w : FinitePlace (D.K n)) (p : ℕ) [Fact p.Prime]
    (odd : p ≠ 2) (above : overPrime w p) (t : ℤ) (sep : (monicQuintic .J (t : ZMod p)).Separable),
    StepUnramified C n w →
    (∃ g, D.stepSign n (placeRestrict D n (.inr w) g) = true) →
    let R := comparison n w p odd above t sep
    (∀ y, R.upper ((finiteLocal D n t w).q.σ y) = R.fibre.φ^[D.residue n p] (R.upper y)) ∧
      (∀ z, R.fibre.φ^[D.residue n p] (R.fibre.φ^[D.residue n p] z) = z → z ∈ R.upper.range)

namespace GoodReductionRules
variable {D : Data} {C : FiniteCompletions D} (G : GoodReductionRules D C)
include G

theorem good_of_ramified {n p : ℕ} [Fact p.Prime] {w : FinitePlace (D.K n)}
    (odd : p ≠ 2) (above : overPrime w p) (t : ℤ) (sep : (monicQuintic .J (t : ZMod p)).Separable)
    (hr : StepRamified C n w) : (finiteLocal D n t w).Good p (D.residue n p) := by
  obtain ⟨a,b⟩ := G.ramified n w p odd above t sep hr
  exact (G.comparison n w p odd above t sep).ramified_good a b

theorem outside_at_unit {n p : ℕ} [Fact p.Prime] {w : FinitePlace (D.K n)}
    (odd : p ≠ 2) (above : overPrime w p) (t : ℤ) (sep : (monicQuintic .J (t : ZMod p)).Separable)
    (r : ℤ) (step : D.radicand n = r) (unit : ¬ (p : ℤ) ∣ r) :
    (finiteLocal D n t w).Outside := by
  classical
  by_cases other : ∃ g, D.stepSign n (placeRestrict D n (.inr w) g) = true
  · have u : StepUnramified C n w := C.unitInertia n w p Fact.out odd above r step unit
    obtain ⟨a,b⟩ := G.unramified n w p odd above t sep u other
    exact (G.comparison n w p odd above t sep).unramified_outside a b
  · let act : placeGal D n (.inr w) → Pic (placeClosure D n (.inr w)) →+
        Pic (placeClosure D n (.inr w)) := (actual D n t).localAct (.inr w)
    exact Coeff.split_outside act (fun g => D.stepSign n (placeRestrict D n (.inr w) g))
      (fun g => Bool.eq_false_iff.mpr fun h => other ⟨g,h⟩)

end GoodReductionRules
end
#print axioms ReductionComparison.ramified_good
#print axioms ReductionComparison.unramified_outside
#print axioms GoodReductionRules.outside_at_unit
end Seven.Tower.Norm
