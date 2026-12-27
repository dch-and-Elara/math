import Tower.NormCharacter
import Tower.NormWitness
import Tower.NormSystem

open NumberField
namespace Seven.Tower.Norm
open Primes Finset
noncomputable section
attribute [local instance] Primes.Data.normNumberField

/-- One arithmetic presentation of the three cohomology groups.
The character and the global group are determined by D and n.
The identifications allow a different presentation in the next step. -/
structure Link (D : Data) (n : ℕ) (V : Type) [Fintype V] (A B U : Type)
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup U] where
  Gv : D.AllPlaces n → Type
  res : ∀ v, Gv v → D.Gamma n
  C : Coeff (D.sites n Gv res)
  E : C.Arithmetic (D.stepSign n) D n V
  site : ∀ v, E.site v = Sum.map id Subtype.val (E.support.label v)
  a : C.Classes ≃+ A
  b : (C.twist (D.stepSign n)).Classes ≃+ B
  u : (C.induced (D.stepSign n)).Classes ≃+ U
  isogeny : E.isogeny_formula

namespace Link
variable {D : Data} {n : ℕ} {V : Type} [Fintype V] {A B U : Type}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup U] (L : Link D n V A B U)

def T : Step D n V A B U := L.E.step.transport L.a L.b L.u

theorem formula (avoid : ¬ D.good 85121) : L.T.SelmerFormula :=
  L.E.step.transport_formula L.a L.b L.u (L.E.formula avoid L.isogeny)

include L in
theorem primary (x : U) : ∃ k : ℕ, (2^k : ℕ) • x = 0 := by
  obtain ⟨y,rfl⟩ := L.u.surjective x
  obtain ⟨k,hk⟩ := (L.C.induced (D.stepSign n)).primary y
  exact ⟨k,by rw [← map_nsmul,hk,map_zero]⟩
end Link

variable (D : Data) (X Y : ℕ → ℚ → Type)
  [∀ n d, AddCommGroup (X n d)] [∀ n d, AddCommGroup (Y n d)]

/-- Y is the family of global point groups. Only finite generation
at rational twists is required, and their ranks are the ranks in descent. -/
structure Realized (m : ℕ) : Prop where
  rational : ∀ s ⊆ range m, ∀ a b,
    Module.Finite ℤ (Y 0 (baseTwist D s a b)) ∧
    Descent (X 0 (baseTwist D s a b)) s a b (Module.finrank ℤ (Y 0 (baseTwist D s a b)))
  a : ∀ s ⊆ range m, ∀ b,
    ∃ (V : Type) (_ : Fintype V)
      (S : Link D 0 V (X 0 (baseTwist D s false b)) (X 0 (baseTwist D s true b))
        (X 1 (firstTwist D s b))),
      S.T.pts.Realizes (Y 0 (baseTwist D s false b)) (Y 0 (baseTwist D s true b))
        (Y 1 (firstTwist D s b)) ∧ S.T.First b
  b : ∀ s ⊆ range m,
    ∃ (V : Type) (_ : Fintype V)
      (S : Link D 1 V (X 1 (firstTwist D s false)) (X 1 (firstTwist D s true))
        (X 2 (packet D s))),
      S.T.pts.Realizes (Y 1 (firstTwist D s false)) (Y 1 (firstTwist D s true))
        (Y 2 (packet D s)) ∧ S.T.Second
  pair : ∀ j < m, ∀ s ⊆ range m, (∀ i ∈ s, j < i) →
    ∃ (V : Type) (_ : Fintype V)
      (S : Link D (j+2) V (X (j+2) (packet D s))
        (X (j+2) (packet D s * D.radicand (j+2))) (X (j+3) (packet D s))),
      S.T.pts.Realizes (Y (j+2) (packet D s))
        (Y (j+2) (packet D s * D.radicand (j+2))) (Y (j+3) (packet D s)) ∧
      S.T.Higher j


namespace Realized
variable {D X Y} {m : ℕ} (H : Realized D X Y m)
include H

theorem family (avoid : ¬ D.good 85121) : Family D X Y m where
  rational := H.rational
  a := by
    intro s hs b
    obtain ⟨V,_,L,hp,hl⟩ := H.a s hs b
    exact ⟨V,_,L.T,hp,L.formula avoid,hl⟩
  b := by
    intro s hs
    obtain ⟨V,_,L,hp,hl⟩ := H.b s hs
    exact ⟨V,_,L.T,hp,L.formula avoid,hl⟩
  pair := by
    intro j hj s hs ha
    obtain ⟨V,_,L,hp,hl⟩ := H.pair j hj s hs ha
    exact ⟨V,_,L.T,hp,L.formula avoid,hl⟩

theorem inputs (avoid : ¬ D.good 85121) (h : ∀ p, D.good p → Signs p) :
    Inputs D X m := (H.family avoid).inputs avoid (signs_of_good D h m)

def steps (H : Realized D X Y m) (avoid : ¬ D.good 85121)
    (h : ∀ p, D.good p → Signs p) : Order.NormSteps m :=
  (H.inputs avoid h).steps avoid

theorem uniform (avoid : ¬ D.good 85121) (h : ∀ p, D.good p → Signs p)
    (j : ℕ) (hj : j ≤ m) :
    Module.finrank ℚ (D.K (j+2)) = 2^(j+2) ∧
    Module.rank ℤ (Y (j+2) 1) = 0 ∧ Finite (Y (j+2) 1) ∧
    Finite (X (j+2) 1) ∧ Nat.card (X (j+2) 1) = 2^((8*(j+2)-6)*2^j+8) :=
  (H.family avoid).uniform avoid h j hj

theorem primary (j : ℕ) (hj : j ≤ m) (s : Finset ℕ) (hs : s ⊆ range m)
    (ha : ∀ i ∈ s, j ≤ i) (x : X (j+2) (packet D s)) : ∃ k : ℕ, (2^k : ℕ) • x = 0 := by
  cases j with
  | zero =>
    obtain ⟨_,_,L,_⟩ := H.b s hs
    exact L.primary x
  | succ j =>
    obtain ⟨_,_,L,_⟩ := H.pair j hj s hs ha
    exact L.primary x

end Realized

open SignAction
theorem arithmetic_tower {N : IntermediateField ℚ Data.L}
    [FiniteDimensional ℚ N] [IsGalois ℚ N] (B : FieldInputs N) (ch : Chebotarev) :
    ∃ D : Data, D.P 0 = 797 ∧ D.Q 0 = 1181 ∧ ¬ D.good 85121 ∧
      (∀ p, D.good p → Signs p) ∧
      ∀ (X Y : ℕ → ℚ → Type) [∀ n d, AddCommGroup (X n d)] [∀ n d, AddCommGroup (Y n d)]
        (m : ℕ), Realized D X Y m →
        ∀ j ≤ m, Module.finrank ℚ (D.K (j+2)) = 2^(j+2) ∧
          Module.rank ℤ (Y (j+2) 1) = 0 ∧ Finite (Y (j+2) 1) ∧
          Finite (X (j+2) 1) ∧ Nat.card (X (j+2) 1) = 2^((8*(j+2)-6)*2^j+8) := by
  obtain ⟨D,p,q,avoid,h,_⟩ := from_fixed_field B ch
  exact ⟨D,p,q,avoid,h,fun _ _ _ _ _ H => H.uniform avoid h⟩

end
#print axioms Coeff.Hom.push
#print axioms Coeff.composites
#print axioms Resolution.Arrow.sequence
#print axioms Step.twice
#print axioms Step.order
#print axioms Local.tested_of_witnesses
#print axioms Realized.inputs
#print axioms Link.formula
#print axioms Realized.primary
#print axioms Realized.steps
#print axioms Realized.uniform
#print axioms arithmetic_tower
end Seven.Tower.Norm
