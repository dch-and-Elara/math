import Article.Widths
import Article.Bipartite

namespace PhasePowers
open Finset
open scoped Classical BigOperators ComplexConjugate Topology
noncomputable section
set_option maxHeartbeats 1300000
variable {I J : Type} {q : ℕ} {z w b : ℂ} {ε δ : ℝ}

namespace Four


open SimpleGraph

def color : Ix→Ix→Ix
  | none, j => j
  | i, none => i
  | some i, some j => if i=j then none else some (-(i+j))

def tone (i j : Ix) : ℤ := if i=none ∨ j=none ∨ i=j then 1 else -1

theorem as_tone (i j) : cell i j=(tone i j:ℂ) := by
  unfold cell tone;split <;> norm_num

theorem table : ∀ i j h l : Ix,
    color i j=color h l ↔ ((i,j)=(h,l)) ∨
      (i≠h ∧ j≠l ∧ tone i j*tone h l=tone i l*tone h j) := by
  decide +kernel

theorem related (p : Perm) (i j h l : Ix) :
    color (index p i) j = color (index p h) l ↔
    (i,j)=(h,l) ∨ (graph (signMatrix p)).Adj (i,j) (h,l) := by
  rw [table]
  change _ ↔ (i,j)=(h,l) ∨ (i≠h ∧ j≠l ∧
    cell (index p i) j*cell (index p h) l = cell (index p i) l*cell (index p h) j)
  simp only [Prod.mk.injEq,(index p).injective.eq_iff,ne_eq,as_tone]
  norm_cast

theorem colors (p : Perm) (i j h l : Ix) :
    component (signMatrix p) i j=component (signMatrix p) h l ↔
    color (index p i) j=color (index p h) l := by
  constructor
  · intro e
    let f := fun a : Ix × Ix => color (index p a.1) a.2
    have m : ∀ a b,(graph (signMatrix p)).Reachable a b → f a=f b := by
      intro a b r
      rw [reachable_iff_reflTransGen] at r
      induction r with
      | refl => rfl
      | tail _ t ih => exact ih.trans ((related p _ _ _ _).mpr (.inr t))
    exact m _ _ (ConnectedComponent.eq.mp e)
  intro d
  rcases (related p i j h l).mp d with e|e
  · exact congrArg _ e
  exact ConnectedComponent.sound e.reachable

theorem comps (p : Perm) : count (signMatrix p)=4 := by
  have r : Function.Bijective (component (signMatrix p) none) := by
    constructor
    · intro i j d;exact (colors p _ _ _ _).mp d
    exact fun D => hits (seed p) D none
  have h := Nat.card_congr (Equiv.ofBijective _ r)
  exact h.symm.trans (by rw [Nat.card_eq_fintype_card,num])

theorem kernel_three (p : Perm) :
    Module.finrank ℝ (directions 2 none (signMatrix p))=3 := by
  have g := formula (seed p) (by decide) num
  rw [comps] at g;omega

theorem sharp_four : IsGreatest (rates 2 (none:Ix)) (1/2) := by
  have a := seed (1:Perm)
  apply (sharp (by decide) num (show (locus 2 (none:Ix)).Nonempty from ⟨_,a.exact⟩)).2
  intro u
  have k := u _ a
  simp [Pass,comps] at k

#print axioms sharp_four

end Four
end
end PhasePowers
