import Tower.NormMain
import Tower.PrimeSystem

namespace Seven.Tower.Norm
open Primes Finset
noncomputable section

variable {D : Data} {X Y : ℕ → ℚ → Type} [∀ n d, AddCommGroup (X n d)]
  [∀ n d, AddCommGroup (Y n d)] {m : ℕ}

theorem Family.uniform (H : Family D X Y m) (avoid : ¬ D.good 85121)
    (h : ∀ p, D.good p → Signs p) (j : ℕ) (hj : j ≤ m) :
    Module.finrank ℚ (D.K (j+2)) = 2^(j+2) ∧
    Module.rank ℤ (Y (j+2) 1) = 0 ∧ Finite (Y (j+2) 1) ∧
    Finite (X (j+2) 1) ∧ Nat.card (X (j+2) 1) = 2^((8*(j+2)-6)*2^j+8) := by
  obtain ⟨hy,hx⟩ := (H.restrict hj).top avoid h
  refine ⟨(D.tower avoid).2.1 _,?_,hy,hx⟩
  rw [Module.rank_eq_zero_iff_isTorsion,← isAddTorsion_iff_isTorsion_int]
  exact isAddTorsion_of_finite

open SignAction
/-- One choice of primes works simultaneously at all finite heights.
The arithmetic family is quantified after the choice of D. -/
theorem from_fixed_field {N : IntermediateField ℚ Data.L}
    [FiniteDimensional ℚ N] [IsGalois ℚ N] (B : FieldInputs N) (ch : Chebotarev) :
    ∃ D : Data, D.P 0 = 797 ∧ D.Q 0 = 1181 ∧ ¬ D.good 85121 ∧
      (∀ p, D.good p → Signs p) ∧
      (∀ j, Step.contribution D j = 2^(j+3)) ∧
      (∀ j p, p = D.P j ∨ p = D.Q j →
        (D.residue (j+2) p = 1 ∨ D.residue (j+2) p = 2) ∧
        Nat.card (D.Places (j+2) p) = 2^(j+2) / D.residue (j+2) p ∧
        D.residue (j+3) p = D.residue (j+2) p ∧
        Nat.card (D.Places (j+3) p) = 2^(j+2) / D.residue (j+2) p) ∧
      ∀ (X Y : ℕ → ℚ → Type) [∀ n d, AddCommGroup (X n d)] [∀ n d, AddCommGroup (Y n d)]
        (m : ℕ), Family D X Y m →
        Module.finrank ℚ (D.K (m+2)) = 2^(m+2) ∧ Module.rank ℤ (Y (m+2) 1) = 0 ∧
        Finite (Y (m+2) 1) ∧ Finite (X (m+2) 1) ∧
        Nat.card (X (m+2) 1) = 2^((8*(m+2)-6)*2^m+8) := by
  obtain ⟨D,_,_,_,_,_,avoid,good,_⟩ := SignAction.system B ch
  have h : ∀ p, D.good p → Signs p := fun p hp => (good p hp).1
  refine ⟨D,D.zero,D.one,avoid,h,Step.contribution_eq D,?_,?_⟩
  · intro j p hp
    have top := D.new_upper avoid j p hp
    rcases hp with rfl|rfl
    · have bot := D.at_new avoid j (2*j) le_rfl
      exact ⟨bot.2.1,bot.2.2,top⟩
    have bot := D.at_new avoid j (2*j+1) (by omega)
    exact ⟨bot.2.1,bot.2.2,top⟩
  intro X Y _ _ m H
  exact H.uniform avoid h m le_rfl

end
#print axioms Family.uniform
#print axioms from_fixed_field
end Seven.Tower.Norm
