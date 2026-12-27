import Tower.PacketLocal
import Tower.UniformOldPacket
import Tower.SeedModel

namespace Seven.Tower.Ambient
open Seven.Descent Seven.Descent.Global Seven.Tower.Uniform Seven.Tower.RationalSites
noncomputable section
variable {C : Norm.Coeff rational} {h : Compatible C} {a : Side} {d : ℤ}

theorem Etale.archived (r : Run) (s : r.side = a) (nd : r.twist ≠ 0)
    (E : Etale h a r.twist) :
    archivedImage (Curves.seedDiagram s nd E).descent s = E.oldImage := by
  subst a
  rfl

theorem Etale.late (E : Etale h a d) :
    Nat.card (E.oldImage latePrime) = 2 ∧
    localize a latePrime (generalBranch a d) ∈ E.oldImage latePrime := by
  have hs : latePrime ∈ support := by decide
  let v : RecordedPlace := ⟨⟨latePrime,.inr (rational_prime hs)⟩,.inr hs⟩
  let A := localChart v (E.ev v) (E.size v)
  have hA : E.oldImage latePrime = A.image := by
    rw [Etale.oldImage,dite_eq_left (Or.inr hs)]
  rw [hA]
  constructor
  · rw [A.card]
    change 2^dimension a latePrime = _
    rw [dimension,late_above]
    cases a <;> decide
  · have he : generalBranch a d = cl (-(d : K a)*Global.theta a) := by
      unfold generalBranch
      change cl (- (d:K a) * (thetaInt a : K a)) = _
      rw [thetaInt_val]
    rw [he]
    exact E.branchAt v

/-- The closed-point formula is imposed for each nonzero twist separately.
No comparison between twists or upper bound at 85121 is included. -/
structure OldCharts (a : Side) where
  E : OldEvaluation a
  empty : E.image 0 latePrime = ⊥
  realization : ∀ d : ℤ, d ≠ 0 → ∃ (C : Norm.Coeff rational) (h : Compatible C)
    (T : Etale h a d), E.image d latePrime = T.oldImage latePrime

theorem OldCharts.late (R : OldCharts a) : LateKummer a R.E where
  finite d := by
    by_cases hd : d = 0
    · subst d; rw [R.empty]; infer_instance
    obtain ⟨_,_,T,e⟩ := R.realization d hd
    rw [e]
    exact Nat.finite_of_card_ne_zero (T.late.1.trans_ne (by decide))
  bound d hd := by
    obtain ⟨_,_,T,e⟩ := R.realization d hd
    rw [e,T.late.1]
  branch d hd := by
    obtain ⟨_,_,T,e⟩ := R.realization d hd
    rw [e]
    exact T.late.2

end
#print axioms Etale.archived
#print axioms OldCharts.late
end Seven.Tower.Ambient
