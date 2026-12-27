import Tower.CurveProfiles
import Tower.FixedField

namespace Seven.Tower.Curves
open Seven.Tower.Jacobian Seven.Tower.Primes Seven.Tower.FixedField Seven.Tower.SignAction
noncomputable section

/-- One tower, with the specified first pair, simultaneously for all heights. -/
def Statement : Prop :=
  ∃ D : Data, D.P 0 = 797 ∧ D.Q 0 = 1181 ∧
  ∃ avoid : ¬ D.good 85121, (∀ m, Conclusion D avoid m) ∧
    ∀ lower : ℕ, ∃ (k : ℕ) (x : Sha2 D avoid (k+2)),
      Module.rank ℤ ↥(rationalOver (D.K (k+2))) = 0 ∧
      lower < addOrderOf x ∧ addOrderOf x = 4 * Module.finrank ℚ (D.K (k+2)) ∧
      x ∉ fromSubfields D (k+2) avoid

theorem fromFamily {N : IntermediateField ℚ Data.L} [FiniteDimensional ℚ N] [IsGalois ℚ N]
    {B : FieldInputs N} (F : Uniform.PrimeFamily B)
    (e : Comparison F.D) (p : ∀ m, Places F.D m) (ct : ∀ m, CT F.D m)
    (a : ∀ m, Rational F m) (t : ∀ m, TopInput (a m)) : Statement := by
  have h : ∀ m, Conclusion F.D F.avoid m :=
    fun m => atHeight (a m) ((p m).quadratic e F.avoid) (ct m) (t m)
  exact ⟨F.D,F.D.zero,F.D.one,F.avoid,h,unbounded h⟩

theorem fromField (ram : RamificationRules) (ray : NarrowRayExistence)
    (hilbert : HilbertSymbols) (ch : Chebotarev)
    (input : ∀ K : Built, let F := K.family ch
      Nonempty (Comparison F.D) ∧ (∀ m, Places F.D m) ∧ (∀ m, CT F.D m) ∧
      ∃ a : ∀ m, Rational F m, Nonempty (∀ m, TopInput (a m))) : Statement := by
  let K := build ram ray hilbert
  obtain ⟨⟨e⟩,p,ct,a,⟨t⟩⟩ := input K
  exact fromFamily (K.family ch) e p ct a t

end
#print axioms fromField
end Seven.Tower.Curves
