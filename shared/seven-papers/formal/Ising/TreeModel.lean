import Ising.TreeLeaves
import Ising.TreeStrict
import Ising.Sequence
import Mathlib.Analysis.Complex.Trigonometric

namespace Ising

open Filter
open scoped Topology

def leafVertex (b : ℕ) : (r : ℕ) → Leaves b r ↪ WordTree b r
  | 0 => Function.Embedding.refl _
  | r+1 => by
    let e := leafVertex b r
    exact
      { toFun := fun x ↦ Sum.inr (x.1, e x.2)
        inj' := fun x y h ↦ by
          have he : (x.1, e x.2) = (y.1, e y.2) := Sum.inr.inj h
          exact Prod.ext (congrArg (fun z : Fin b × WordTree b r ↦ z.1) he)
            (e.injective (congrArg (fun z : Fin b × WordTree b r ↦ z.2) he)) }

theorem leafVertex_depth (b r : ℕ) (x : Leaves b r) :
    wordDepth b r (leafVertex b r x) = r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    change wordDepth b r (leafVertex b r x.2) + 1 = r+1
    rw [ih]

theorem leafVertex_distance (b r : ℕ) (x y : Leaves b r) :
    wordDist b r (leafVertex b r x) (leafVertex b r y) = leafDistance b r x y := by
  induction r with
  | zero => rfl
  | succ r ih =>
    change (if x.1 = y.1 then wordDist b r (leafVertex b r x.2) (leafVertex b r y.2) else
      (wordDepth b r (leafVertex b r x.2) + 1) + (wordDepth b r (leafVertex b r y.2)+1)) =
        leafDistance b (r+1) x y
    rw [ih, leafVertex_depth, leafVertex_depth]
    simp only [leafDistance, two_mul]

def RegularBall (b : ℕ) : ℕ → Type
  | 0 => PUnit
  | r+1 => PUnit ⊕ (Fin (b+1) × WordTree b r)

instance (b : ℕ) (r : ℕ) : Fintype (RegularBall b r) := by
  cases r
  · exact inferInstanceAs (Fintype PUnit)
  · exact inferInstanceAs (Fintype (PUnit ⊕ (Fin (b+1) × WordTree b _)))

noncomputable instance (b r : ℕ) : DecidableEq (RegularBall b r) := Classical.decEq _

def ballDist (b : ℕ) : (r : ℕ) → RegularBall b r → RegularBall b r → ℕ
  | 0, _, _ => 0
  | _+1, Sum.inl _, Sum.inl _ => 0
  | r+1, Sum.inl _, Sum.inr (_, y) => wordDepth b r y+1
  | r+1, Sum.inr (_, x), Sum.inl _ => wordDepth b r x+1
  | r+1, Sum.inr (i,x), Sum.inr (j,y) =>
    if i = j then wordDist b r x y else (wordDepth b r x+1) + (wordDepth b r y+1)

theorem wordDist_symm (b r : ℕ) (x y : WordTree b r) :
    wordDist b r x y = wordDist b r y x := by
  induction r with
  | zero => rfl
  | succ r ih =>
    change PUnit ⊕ (Fin b × WordTree b r) at x y
    cases x <;> cases y
    · rfl
    · rfl
    · rfl
    · rename_i s t
      obtain ⟨i,x⟩ := s
      obtain ⟨j,y⟩ := t
      by_cases h : i = j
      · simp [wordDist, h, ih]
      · simp [wordDist, h, Ne.symm h, Nat.add_comm]

theorem ballDist_symm (b r : ℕ) (x y : RegularBall b r) :
    ballDist b r x y = ballDist b r y x := by
  cases r with
  | zero => rfl
  | succ r =>
    change PUnit ⊕ (Fin (b+1) × WordTree b r) at x y
    cases x <;> cases y
    · rfl
    · rfl
    · rfl
    · rename_i s t
      obtain ⟨i,x⟩ := s
      obtain ⟨j,y⟩ := t
      by_cases h : i = j
      · simp [ballDist, h, wordDist_symm]
      · simp [ballDist, h, Ne.symm h, Nat.add_comm]

def regularLeaf (b : ℕ) : (r : ℕ) → Leaves b r ↪ RegularBall b r
  | 0 => Function.Embedding.refl _
  | r+1 => by
    let e := leafVertex b r
    let up : Fin b ↪ Fin (b+1) :=
      ⟨Fin.castLE (Nat.le_succ b), fun _ _ h ↦
        Fin.ext (congrArg (fun a : Fin (b+1) ↦ a.val) h)⟩
    exact
      { toFun := fun x ↦ Sum.inr (up x.1, e x.2)
        inj' := fun x y h ↦ by
          have he : (up x.1, e x.2) = (up y.1, e y.2) := Sum.inr.inj h
          exact Prod.ext (up.injective (congrArg Prod.fst he)) (e.injective (congrArg Prod.snd he)) }

theorem regularLeaf_distance (b r : ℕ) (x y : Leaves b r) :
    ballDist b r (regularLeaf b r x) (regularLeaf b r y) = leafDistance b r x y := by
  cases r with
  | zero => rfl
  | succ r =>
    change (if Fin.castLE (Nat.le_succ b) x.1 = Fin.castLE (Nat.le_succ b) y.1 then
      wordDist b r (leafVertex b r x.2) (leafVertex b r y.2) else
      (wordDepth b r (leafVertex b r x.2)+1) + (wordDepth b r (leafVertex b r y.2)+1)) =
        leafDistance b (r+1) x y
    have he : Fin.castLE (Nat.le_succ b) x.1 = Fin.castLE (Nat.le_succ b) y.1 ↔ x.1 = y.1 :=
      ⟨fun h ↦ Fin.ext (congrArg (fun a : Fin (b+1) ↦ a.val) h),
        congrArg (Fin.castLE (Nat.le_succ b))⟩
    simp only [he, leafVertex_distance, leafVertex_depth, leafDistance, two_mul]

/-- Nearest-neighbor Ising interactions on the centered finite regular ball. -/
noncomputable def ballInteraction (b r : ℕ) (β : ℝ) (hβ : 0 ≤ β) : Interaction (RegularBall b r) where
  J s t := if s ≠ t ∧ ballDist b r s t = 1 then β else 0
  symm s t := by
    have he : s ≠ t ∧ ballDist b r s t = 1 ↔ t ≠ s ∧ ballDist b r t s = 1 :=
      and_congr (not_congr eq_comm) (by rw [ballDist_symm b r s t])
    simp only [he]
  nonneg _ _ := by split <;> simp_all
  diagonal s := by simp

/-- Standard free-tree two-point function, specialized to the explicit balls. -/
def BallTwoPoint (b : ℕ) (β : ℝ) (hβ : 0 ≤ β) : Prop :=
  ∀ r x y, corr (ballInteraction b r β hβ) x y = (Real.tanh β) ^ ballDist b r x y

theorem regular_ball_critical_norm (b : ℕ) (hb : 1 < b) (β : ℝ) (hβ : 0 ≤ β)
    (hθ : (b : ℝ) * (Real.tanh β)^2 = 1) (hFree : BallTwoPoint b β hβ) :
    Tendsto (fun r ↦ matrixNorm (correlationMatrix (ballInteraction b r β hβ))) atTop atTop :=
  critical_leaf_blocks_diverge (fun r ↦ ballInteraction b r β hβ) b hb (Real.tanh β) hθ
    (regularLeaf b) (fun r x y ↦ by rw [hFree, regularLeaf_distance])

theorem regular_ball_critical_boolean (b : ℕ) (hb : 1 < b) (β : ℝ) (hβ : 0 ≤ β)
    (hθ : (b : ℝ) * (Real.tanh β)^2 = 1) (hFree : BallTwoPoint b β hβ)
    (hc : ∀ r, MonotoneBoundaryCoupling (ballInteraction b r β hβ))
    (hL : ∀ r, Lebowitz (ballInteraction b r β hβ)) :
    ∃ (p : ℕ → ℝ) (hp : ∀ r, 0 ≤ p r) (h1 : ∀ r, p r ≤ 1)
      (f : ∀ r, ZeroState (RegularBall b r) → ℝ),
      Tendsto p atTop (𝓝 0) ∧ (∀ r s, f r s = 1 ∨ f r s = -1) ∧
      (∀ᶠ r in atTop, 87/256 ≤ variance (zeroLaw (ballInteraction b r β hβ)) (f r)) ∧
      Tendsto (fun r ↦ jointClue (zeroLaw (ballInteraction b r β hβ))
        (bernoulliMask (p r) (hp r) (h1 r)) (f r)) atTop (𝓝 1) :=
  divergence_gives_boolean_sequence (fun r ↦ ballInteraction b r β hβ) hc hL
    (regular_ball_critical_norm b hb β hβ hθ hFree)

end Ising
