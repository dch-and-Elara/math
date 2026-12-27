import Network.FormatGridFiber
import Network.FormatDefinability

namespace Network.Language
open Set MeasureTheory
open scoped ENNReal
noncomputable section

variable {n : ℕ}
abbrev Dimensions (n : ℕ) := FormatFiberTheory (fun _ : Fin n => ℝ)

/-- The family predicate always includes the parameter space, with its
fixed definable presentation. Restricting one coordinate enlarges that
space by one scalar. Uniform finiteness applies to one formula at a time. -/
structure Uniform (T : Dimensions n) where
  family : {Θ : Type} → {k : ℕ} → (Fin k → Fin n) → (Θ → Set (Block k)) → Prop
  unary : {Θ : Type} → Fin n → (Θ → Set ℝ) → Prop
  instanceDef : ∀ {Θ : Type} {k} {j : Fin k → Fin n} {F : Θ → Set (Block k)},
    family j F → ∀ t, T.productDef j (F t)
  sections : ∀ {Θ : Type} {k} {j : Fin (k+1) → Fin n} {F : Θ → Set (Block (k+1))},
    family j F →
    family (j ∘ (0 : Fin (k+1)).succAbove) (fun t : Θ × ℝ =>
      Prod.mk t.2 ⁻¹' ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k+1) => ℝ) 0).symm ⁻¹' F t.1))
  threshold : ∀ {Θ : Type} {k} {j : Fin (k+1) → Fin n} {F : Θ → Set (Block (k+1))},
    family j F → ∀ r : ℤ, unary (j 0) (fun t =>
      {x | r ≤ T.productDim (j ∘ (0 : Fin (k+1)).succAbove)
        (Prod.mk x ⁻¹' ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k+1) => ℝ) 0).symm ⁻¹' F t))})
  finite : ∀ {Θ : Type} {i : Fin n} {F : Θ → Set ℝ}, unary i F →
    ∃ N : ℕ, ∀ t, T.localDim i (F t) < 1 → (F t).Finite ∧ (F t).ncard ≤ N

variable {T : Dimensions n} (D : Uniform T)

def Small (N : ℕ) {k : ℕ} (A : Set (Block k)) : Prop :=
  FormatSmall (X:=fun _ : Fin k => ℝ) (fun _ E => E.Finite ∧ E.ncard ≤ N) A

theorem Uniform.uniform_small {k : ℕ} {Θ : Type} {j : Fin k → Fin n}
    {F : Θ → Set (Block k)} (hF : D.family j F) :
    ∃ N, ∀ t, T.productDim j (F t) < k → Small N (F t) := by
  induction k generalizing Θ with
  | zero =>
    refine ⟨0,fun t ht => ?_⟩
    change F t = ∅
    by_contra! h
    exact (not_lt.mpr (T.nonemptyDim (D.instanceDef hF t) h)) (by simpa using ht)
  | succ k ih =>
    obtain ⟨N,hn⟩ := D.finite (D.threshold hF k)
    obtain ⟨M,hm⟩ := ih (D.sections hF)
    refine ⟨max N M,fun t ht => ?_⟩
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k+1) => ℝ) 0
    let B := {x | (k:ℤ) ≤ T.productDim (j ∘ (0 : Fin (k+1)).succAbove)
      (Prod.mk x ⁻¹' (e.symm ⁻¹' F t))}
    have hf := D.instanceDef hF t
    obtain ⟨hb,le⟩ := T.threshold hf k
    have hd : T.localDim (j 0) B < 1 := by
      by_cases h : B.Nonempty
      · have h' : T.localDim (j 0) B + k ≤ T.productDim j (F t) := le (by omega) h
        omega
      · rw [not_nonempty_iff_eq_empty.mp h]
        exact (T.localEmptyDim _).trans (by decide)
    obtain ⟨fin,card⟩ := hn t hd
    refine ⟨T.productMeasurable hf,B,T.localMeasurable hb,⟨fin,card.trans (le_max_left _ _)⟩,?_⟩
    intro x hx
    exact format_small_mono (fun _ _ h => ⟨h.1,h.2.trans (le_max_right _ _)⟩)
      (hm (t,x) (lt_of_not_ge hx))

end
#print axioms Uniform.uniform_small
end Network.Language
