import Quantum.Perp
import Mathlib.Analysis.Matrix.Order

open scoped BigOperators Matrix ComplexConjugate ComplexOrder MatrixOrder
open Matrix
set_option linter.unusedSectionVars false

namespace Quantum

variable {ι M R K : Type} [Fintype ι] [DecidableEq ι]

def Unassisted (S : Submodule ℂ (Sq ι)) (M : Type) : Prop :=
  ∃ x : M → ι → ℂ, (∀ m, star (x m) ⬝ᵥ x m = 1) ∧
    ∀ m l, m ≠ l → outer (x m) (x l) ∈ perp S

theorem no_two_unassisted {S : Submodule ℂ (Sq ι)}
    (h : ∀ x y : ι → ℂ, x ≠ 0 → y ≠ 0 → outer x y ∉ perp S)
    (hc : Unassisted S M) : Subsingleton M := by
  obtain ⟨x,hx,hcross⟩ := hc
  have hn (m : M) : x m ≠ 0 := by
    intro hz
    have := hx m
    simp [hz] at this
  exact ⟨fun m l => by
    by_contra he
    exact h _ _ (hn m) (hn l) (hcross m l he)⟩

theorem one_unassisted [Nonempty ι] (S : Submodule ℂ (Sq ι)) :
    Unassisted S Unit := by
  classical
  let i : ι := Classical.choice inferInstance
  refine ⟨fun _ => Pi.single i 1, ?_, fun _ _ h => (h (Subsingleton.elim _ _)).elim⟩
  intro m
  simp [dotProduct, Pi.single_apply]

def wrong [Fintype R] (S : Submodule ℂ (Sq ι)) (ρ : Sq R)
    (E : M → K → Matrix ι R ℂ) : Prop :=
  ∀ m l, m ≠ l → ∀ j k, E m j * ρ * (E l k)ᴴ ∈ perp S

/-- The faithful Kraus formulation of the DSW generalized criterion.
Kraus lists of unequal lengths can be padded by zero operators. -/
structure GeneralizedCode (S : Submodule ℂ (Sq ι)) (M R K : Type)
    [Fintype R] [DecidableEq R] [Fintype K] where
  density : Sq R
  faithful : density.PosDef
  trace_one : trace density = 1
  encoder : M → K → Matrix ι R ℂ
  full_effect : ∀ m, (∑ j, (encoder m j)ᴴ * encoder m j).PosDef
  cross : wrong S density encoder

/-- The ordinary criterion with a trace-preserving Kraus map for each message. -/
structure OrdinaryCode (S : Submodule ℂ (Sq ι)) (M R K : Type)
    [Fintype R] [DecidableEq R] [Fintype K] where
  density : Sq R
  positive : density.PosSemidef
  trace_one : trace density = 1
  encoder : M → K → Matrix ι R ℂ
  trace_preserving : ∀ m, ∑ j, (encoder m j)ᴴ * encoder m j = 1
  cross : wrong S density encoder

abbrev UnitaryCode (S : Submodule ℂ (Sq ι)) (M : Type) :=
  OrdinaryCode S M ι Unit

end Quantum
