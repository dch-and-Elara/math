import Weights.Periods
import Mathlib.Combinatorics.Matroid.Rank.ENat
import Mathlib.Combinatorics.Matroid.Minor.Contract
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Group.Pointwise.Set.Basic

/-! Schrijver–Seymour for list weights, using Mathlib's abstract matroids.
The ambient type may have elements outside the ground set. -/
noncomputable section
open Set Journal.Weights
namespace SS3
variable {E G Q : Type*} [AddCommGroup G] [AddCommGroup Q]

def rk (M : Matroid E) (X : Set E) : ℕ := (M.eRk X).toNat

def rank (M : Matroid E) : ℕ := M.eRank.toNat

def fibre (W : E → Set G) (g : G) : Set E := {e | g ∈ W e}

def sums (M : Matroid E) (W : E → Set G) : Set G :=
  {s | ∃ B : Finset E, M.IsBase (B : Set E) ∧
    ∃ f : E → G, (∀ e ∈ B, f e ∈ W e) ∧ ∑ e ∈ B, f e = s}

def mass (M : Matroid E) (W : E → Set G) : ℕ :=
  ∑ᶠ g, rk M (fibre W g)

def project (q : G →+ Q) (W : E → Set G) : E → Set Q := fun e => q '' W e

def Valid (W : E → Set G) : Prop := ∀ e, (W e).Nonempty

def FineBound (M : Matroid E) (W : E → Set G) : Prop :=
  1 + mass M W ≤ (sums M W).ncard + rank M

/-- Equivalent to |S| ≥ |H| (1 − r + ∑_Q r(E_Q)), avoiding truncated subtraction. -/
def Bound (M : Matroid E) (W : E → Set G) : Prop :=
  let S := sums M W
  let H := periods S
  Nat.card H * (1 + mass M (project (periodQuotient S) W)) ≤ S.ncard + Nat.card H * rank M

def Saturated (M : Matroid E) (W : E → Set G) : Prop :=
  ∀ V : E → Set G, (∀ e, W e ⊆ V e) → sums M V ⊆ sums M W → ∀ e, V e ⊆ W e

end SS3
