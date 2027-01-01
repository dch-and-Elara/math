import Article.Escape
import Article.Restriction

namespace ReadOnce
open Finset
noncomputable section
set_option maxHeartbeats 620000

theorem global_fei {A : Cube} {f : Func A} (h : Read f) :
    spectral f ≤ (Real.pi^2/2)*total f := by
  induction f using WellFounded.induction (measure (fun f : Func A => (active f).card)).wf with
  | h f ih =>
    by_cases e : ∀ i, inf f i = 0
    · have zero : spectral f = 0 := by
        rcases inactive h e with a|a
        · rw [funext a];exact spectral_const A 0 (.inl rfl)
        rw [funext a];exact spectral_const A 1 (.inr rfl)
      simp [zero,total,e]
    push Not at e
    obtain ⟨i,ne⟩ := e
    have t := lt_of_le_of_ne (inf_ge f i) ne.symm
    have l := (div_lt_iff₀ t).mp (strict_upper h i t)
    unfold loss at l
    have a := ih _ (fewer h i t false) (h.fixed i false)
    have b := ih _ (fewer h i t true) (h.fixed i true)
    have g := congrArg (fun y => Real.pi^2/2*y) (total_fix h i)
    linarith

#print axioms global_fei
end
end ReadOnce
