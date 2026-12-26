import SS3.Count

/-! Common notation for the rank-three obstruction. -/
open Set Journal.Weights
open scoped Classical Pointwise Matroid
noncomputable section
namespace SS3
variable {E G : Type*} [AddCommGroup G]

def profile (M : Matroid E) (W : E → Set G) (g : G) := rk M (fibre W g)
def through (M : Matroid E) (W : E → Set G) (e : E) :=
  W e + sums (M ／ ({e} : Set E)) W

def Actual (M : Matroid E) (W : E → Set G) (H : AddSubgroup G) : Prop :=
  ∃ e, M.IsNonloop e ∧ periods (W e) = H

/-- Only the negation of the target after projection, saturation and removing ranks ≤ 2. -/
structure Bad (M : Matroid E) (W : E → Set G) : Prop where
  valid : Valid W
  sat : Saturated M W
  rank_eq : rank M = 3
  aper : Aperiodic (sums M W)
  excess : (sums M W).ncard + 3 ≤ mass M W

def total {ι : Type*} (R : ι → ℕ) : ℕ := ∑ᶠ i, R i
def Invariant (H : AddSubgroup G) (R : G → ℕ) : Prop :=
  ∀ x, ∀ h ∈ H, R (x + h) = R x

def restore [Finite G] (H : AddSubgroup G) (R : G → ℕ) (x : G) : ℕ :=
  let := Fintype.ofFinite H
  Finset.univ.sup (fun h : H => R (x + h.val))

def Envelope [Finite G] (S : Set G) (R : G → ℕ) (H : AddSubgroup G) : Prop :=
  total (restore H R) ≤ (core H S).ncard + 2 * Nat.card H

def partialMass (S : Set G) (H : AddSubgroup G) : ℕ := (S \ core H S).ncard

end SS3
