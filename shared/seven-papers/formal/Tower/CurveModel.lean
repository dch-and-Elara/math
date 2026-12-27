import Tower.SeedModel
import Tower.KummerTop
import Tower.CasselsStage
import Tower.CurveTower
import Tower.CompareCurve
import Tower.UniformFullRay

open NumberField
namespace Seven.Tower.Curves
open Seven.Tower.Jacobian Seven.Tower.Primes Seven.Tower.Primes.Data Seven.Tower.Norm
open Seven.Tower.FixedField Seven.Tower.SignAction Seven.Tower.RationalSites
open Seven.Tower.Compare Seven.Descent.Global Seven.Characters
noncomputable section
attribute [local instance] normNumberField

def Stages (D : Data) : Prop :=
  ∀ (n : ℕ) (d : ℚ), d ≠ 0 → ∀ T : Finset (FinitePlace (D.K n)),
    ∃ S : Stage D n d, T ⊆ S.H.support.finite

variable {B : Built} (F : Uniform.FullPrimeFamily B)
abbrev data := F.family.D

/-- One rational system for the entire sequence of fields. -/
structure Ground where
  models : ∀ u v, SeedModel (data F) u v
  dual : ∀ u v, (u || v) = true → (models u v).Polarized
  evaluation : ∀ u v (h : (u || v) = true),
    ((models u v).compatibility h (dual u v h)).LocalFormula
  packet : ∀ S, ∀ hs : Finset.Nonempty S, ∀ u v, NonemptyData F.family S hs u v

variable {F}
def Ground.rational (G : Ground F) (m : ℕ) : Rational F.family m where
  initial u v := (G.models u v).old
  pair u v h := ((G.models u v).compatibility h (G.dual u v h)).cross (G.evaluation u v h)
  more S _ := G.packet S

/-- A single étale base change law, for every split twist and every height. -/
structure Heights (G : Ground F) where
  model : ∀ m, Quartic (data F) m
  root : ∀ (m : ℕ) (u v : Bool) (a : Cube (m+2))
    (eq : scalar (data F) u v = (data F).twist a),
      (model m).RootMap F.family.avoid eq (G.models u v).old.Jmap
  duality : ∀ m, Seven.Tower.CT.CubeLaw geometric (signature (data F) (m+2))

def Heights.input {G : Ground F} (L : Heights G) (m : ℕ) : TopInput (G.rational m) where
  Q := L.model m
  a := (L.model m).natural_of_root _ _ _ (L.root m true false _ (head1 _ m))
  b := (L.model m).natural_of_root _ _ _ (L.root m false true _ (head2 _ m))
  c := (L.model m).natural_of_root _ _ _ (L.root m true true _ (head3 _ m))

theorem assemble (abs : RationalCompletions) (rel : RelativeCompletions)
    (A : Geometry (data F)) (p : Stages (data F) → ∀ m, Places (data F) m)
    (G : Ground F) (L : Heights G) : Statement := by
  let E := curveComparison (data F) F.family.avoid abs rel
  exact fromFamily F.family E (p (A.stages E F.family.avoid))
    (fun m => Seven.Tower.CT.atTop (L.duality m)) G.rational L.input

theorem choose (ram : RamificationRules) (ray : NarrowRayExistence)
    (hilbert : HilbertSymbols) (ch : Chebotarev)
    (abs : RationalCompletions) (rel : RelativeCompletions)
    (arith : ∀ (K : Built) (F : Uniform.FullPrimeFamily K),
      Nonempty (Geometry (data F)) ∧ (Stages (data F) → ∀ m, Places (data F) m) ∧
      ∃ G : Ground F, Nonempty (Heights G)) : Statement := by
  let K := build ram ray hilbert
  let F := Uniform.chooseFullFamily K hilbert.charts ch
  obtain ⟨⟨A⟩,p,G,⟨L⟩⟩ := arith K F
  exact assemble abs rel A p G L

end
#print axioms choose
end Seven.Tower.Curves
