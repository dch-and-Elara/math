import Tower.GeometricPoints
import Tower.AffineSmooth
import Tower.NormTower
import Tower.DetectMain

namespace Seven.Tower.Jacobian
open Seven.Tower.Norm Seven.Tower.RationalSites Seven.Tower.Primes
  Seven.Tower.Detection Seven.Descent
noncomputable section

abbrev J (F : Data) := points F geometric
abbrev Sh (F : Data) := sha F geometric
abbrev top (F : Data) (n : ℕ) := (geometric.weil (signature F n)).Classes
abbrev parts (F : Data) (n : ℕ) := geometric.components (signature F n)

variable {F : Data} {m : ℕ}

theorem at_level (avoid : ¬ F.good 85121) (sg : ∀ p, F.good p → Signs p)
    (H : Realized F (Sh F) (J F) m)
    (P : PairData (parts F (m+2)))
    {G : Type} [AddCommGroup G]
    (R : Target F (m+2) Data.originalEmbedding (J F (m+2) 1) (top F (m+2)) G)
    (a : Leaf R (parts F (m+2)) (headChar m 1 0) Archive.J1)
    (b : Leaf R (parts F (m+2)) (headChar m 0 1) Archive.J2)
    (c : Leaf R (parts F (m+2)) (headChar m 1 1) Archive.J3) :
    Outcome F (J F) geometric (signature F (m+2)) := by
  have fam := H.family avoid
  have := (fam.top avoid sg).1
  obtain ⟨labels,hits,detect⟩ := construct R (parts F (m+2)) avoid a b c
  exact fam.cohomological geometric (signature F (m+2)) avoid sg
    (RationalSites.compare F geometric avoid m) P labels hits _ (Data.model_satisfied _) detect

/-- The same curve, the same prime sequence and actual Weil cohomology at
all levels. The descent, local isogeny and Cassels–Tate inputs remain explicit. -/
theorem tower {N : IntermediateField ℚ Data.L}
    [FiniteDimensional ℚ N] [IsGalois ℚ N]
    (B : SignAction.FieldInputs N) (ch : SignAction.Chebotarev) :
    ∃ F : Data, F.P 0 = 797 ∧ F.Q 0 = 1181 ∧ ¬ F.good 85121 ∧
      (∀ p, F.good p → Signs p) ∧
      ∀ (m : ℕ), Realized F (Sh F) (J F) m → PairData (parts F (m+2)) →
      ∀ (G : Type) [AddCommGroup G]
        (R : Target F (m+2) Data.originalEmbedding (J F (m+2) 1) (top F (m+2)) G),
        Leaf R (parts F (m+2)) (headChar m 1 0) Archive.J1 →
        Leaf R (parts F (m+2)) (headChar m 0 1) Archive.J2 →
        Leaf R (parts F (m+2)) (headChar m 1 1) Archive.J3 →
        Outcome F (J F) geometric (signature F (m+2)) := by
  obtain ⟨D,hp,hq,avoid,sg,_⟩ := from_fixed_field B ch
  exact ⟨D,hp,hq,avoid,sg,fun _ fam P _ _ R => at_level avoid sg fam P R⟩

end
#print axioms at_level
#print axioms tower
end Seven.Tower.Jacobian
