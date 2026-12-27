import Tower.NormGoodReduction
import Descent.FirstPair

namespace Seven.Tower.Norm
open Seven.Descent
noncomputable section

theorem first_split_at2 : IsSquare (-79 : @PadicInt 2 ⟨by decide⟩) := by
  let _ : Fact (Nat.Prime 2) := ⟨by decide⟩
  simpa using Padic.scalar_two (-79) 1 (by decide) (by decide)

theorem first_split_at11 : IsSquare (-79 : @PadicInt 11 ⟨by decide⟩) := by
  let _ : Fact (Nat.Prime 11) := ⟨by decide⟩
  simpa using Padic.scalar_odd 11 (-79) 3 (by decide) (by decide) (by decide)

theorem second_split_at11 : IsSquare (-1617299 : @PadicInt 11 ⟨by decide⟩) := by
  let _ : Fact (Nat.Prime 11) := ⟨by decide⟩
  simpa using Padic.scalar_odd 11 (-1617299) 3 (by decide) (by decide) (by decide)

theorem seed_at19 : IsSquare (941257 : @PadicInt 19 ⟨by decide⟩) := by
  let _ : Fact (Nat.Prime 19) := ⟨by decide⟩
  simpa using Padic.scalar_odd 19 941257 4 (by decide) (by decide) (by decide)

theorem seed_at79 : IsSquare (941257 : @PadicInt 79 ⟨by decide⟩) := by
  let _ : Fact (Nat.Prime 79) := ⟨by decide⟩
  simpa using Padic.scalar_odd 79 941257 29 (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
/-- At 85121 the seed packet is a nonsquare rational unit. At this
prime the branch comparison must take place in the quartic algebra. -/
theorem seed_at85121 : ¬ IsSquare (941257 : ZMod 85121) := by
  let _ : Fact (Nat.Prime 85121) := ⟨by norm_num⟩
  have hn : (941257 : ZMod 85121)^42560 ≠ 1 := by decide +kernel
  rintro ⟨x,hx⟩
  have nz : x ≠ 0 := by
    intro hx0
    rw [hx0,zero_mul] at hx
    exact (by decide : (941257 : ZMod 85121) ≠ 0) hx
  apply hn
  rw [hx,← pow_two,← pow_mul]
  exact ZMod.pow_card_sub_one_eq_one nz

/-- Hensel application on any old odd rational completion. The
unit square residue is allowed to be checked separately for each prime. -/
theorem old_unit_square {p : ℕ} [Fact p.Prime] (odd : p ≠ 2) (t r : ℤ)
    (unit : ¬ (p : ℤ) ∣ r) (residue : (p : ℤ) ∣ t-r^2) : IsSquare (t : ℤ_[p]) :=
  Padic.scalar_odd p t r odd unit residue

end
#print axioms first_split_at2
#print axioms first_split_at11
#print axioms second_split_at11
#print axioms seed_at19
#print axioms seed_at79
#print axioms seed_at85121
end Seven.Tower.Norm
