import Ising.TreeBallStrict

namespace Ising

open Finset

/-- The root and the vertices addressed by a first branch followed by a word
in the b forward directions. Words are stored in root-to-vertex order. -/
abbrev TreeVertex (b : ℕ) : Type := PUnit ⊕ (Fin (b+1) × List (Fin b))

def treeDepth {b : ℕ} : TreeVertex b → ℕ
  | .inl _ => 0
  | .inr (_, l) => l.length+1

def wordAddress (b : ℕ) : (r : ℕ) → WordTree b r → List (Fin b)
  | 0, _ => []
  | _+1, .inl _ => []
  | r+1, .inr (i, x) => i :: wordAddress b r x

theorem wordAddress_length (b r : ℕ) (s : WordTree b r) :
    (wordAddress b r s).length = wordDepth b r s := by
  induction r with
  | zero => rfl
  | succ r ih =>
    change PUnit ⊕ (Fin b × WordTree b r) at s
    cases s with
    | inl x => rfl
    | inr x => rcases x with ⟨i, x⟩; simp [wordAddress, wordDepth, ih]

theorem wordAddress_length_le (b r : ℕ) (s : WordTree b r) :
    (wordAddress b r s).length ≤ r := by
  induction r with
  | zero => exact Nat.le_refl _
  | succ r ih =>
    change PUnit ⊕ (Fin b × WordTree b r) at s
    cases s with
    | inl _ => exact Nat.zero_le _
    | inr x => rcases x with ⟨i,x⟩; simpa [wordAddress] using Nat.succ_le_succ (ih x)

theorem wordAddress_injective (b r : ℕ) : Function.Injective (wordAddress b r) := by
  induction r with
  | zero =>
    intro x y _
    change PUnit at x y
    exact Subsingleton.elim x y
  | succ r ih =>
    intro x y h
    change PUnit ⊕ (Fin b × WordTree b r) at x y
    cases x with
    | inl x =>
      cases y with
      | inl y => exact congrArg Sum.inl (Subsingleton.elim x y)
      | inr y => rcases y with ⟨j,y⟩; simp [wordAddress] at h
    | inr x =>
      rcases x with ⟨i,x⟩
      cases y with
      | inl y => simp [wordAddress] at h
      | inr y =>
        rcases y with ⟨j,y⟩
        have hxy : i :: wordAddress b r x = j :: wordAddress b r y := h
        obtain ⟨rfl, he⟩ := List.cons.inj hxy
        rw [ih he]

theorem wordAddress_complete (b r : ℕ) (l : List (Fin b)) (h : l.length ≤ r) :
    ∃ s : WordTree b r, wordAddress b r s = l := by
  induction r generalizing l with
  | zero =>
    have hl : l = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp h)
    exact ⟨PUnit.unit, hl.symm⟩
  | succ r ih =>
    cases l with
    | nil => exact ⟨Sum.inl PUnit.unit, rfl⟩
    | cons i l =>
      obtain ⟨x, hx⟩ := ih l (Nat.le_of_succ_le_succ h)
      exact ⟨Sum.inr (i,x), by simp [wordAddress, hx]⟩

def treeAddress (b : ℕ) : (r : ℕ) → RegularBall b r → TreeVertex b
  | 0, _ => .inl PUnit.unit
  | _+1, .inl _ => .inl PUnit.unit
  | r+1, .inr (i, x) => .inr (i, wordAddress b r x)

theorem treeAddress_depth (b r : ℕ) (s : RegularBall b r) :
    treeDepth (treeAddress b r s) = ballDepth b r s := by
  cases r with
  | zero => rfl
  | succ r =>
    change PUnit ⊕ (Fin (b+1) × WordTree b r) at s
    cases s with
    | inl x => rfl
    | inr x => rcases x with ⟨i,x⟩; simp [treeDepth, treeAddress, ballDepth, wordAddress_length]

theorem treeAddress_depth_le (b r : ℕ) (s : RegularBall b r) :
    treeDepth (treeAddress b r s) ≤ r := by
  cases r with
  | zero => exact Nat.le_refl _
  | succ r =>
    change PUnit ⊕ (Fin (b+1) × WordTree b r) at s
    cases s with
    | inl _ => exact Nat.zero_le _
    | inr x => rcases x with ⟨i,x⟩; simpa [treeDepth, treeAddress] using
        Nat.succ_le_succ (wordAddress_length_le b r x)

theorem treeAddress_injective (b r : ℕ) : Function.Injective (treeAddress b r) := by
  cases r with
  | zero =>
    intro x y _
    change PUnit at x y
    exact Subsingleton.elim x y
  | succ r =>
    intro x y h
    change PUnit ⊕ (Fin (b+1) × WordTree b r) at x y
    cases x with
    | inl x =>
      cases y with
      | inl y => exact congrArg Sum.inl (Subsingleton.elim x y)
      | inr y => rcases y with ⟨j,y⟩; simp [treeAddress] at h
    | inr x =>
      rcases x with ⟨i,x⟩
      cases y with
      | inl y => simp [treeAddress] at h
      | inr y =>
        rcases y with ⟨j,y⟩
        have hp : (i,wordAddress b r x) = (j,wordAddress b r y) := Sum.inr.inj h
        have hi : i = j := congrArg Prod.fst hp
        have hxy := wordAddress_injective b r (congrArg Prod.snd hp)
        subst j
        rw [hxy]

theorem treeAddress_complete (b r : ℕ) (v : TreeVertex b) (hv : treeDepth v ≤ r) :
    ∃ s : RegularBall b r, treeAddress b r s = v := by
  cases v with
  | inl v =>
    cases v
    cases r with
    | zero => exact ⟨PUnit.unit, rfl⟩
    | succ r => exact ⟨Sum.inl PUnit.unit, rfl⟩
  | inr v =>
    obtain ⟨i,l⟩ := v
    change l.length+1 ≤ r at hv
    cases r with
    | zero => omega
    | succ r =>
      obtain ⟨s, hs⟩ := wordAddress_complete b r l (Nat.le_of_succ_le_succ hv)
      exact ⟨Sum.inr (i,s), by simp [treeAddress, hs]⟩

def treeBallEmbedding (b r : ℕ) : RegularBall b r ↪ TreeVertex b :=
  ⟨treeAddress b r, treeAddress_injective b r⟩

noncomputable def treeBallEquiv (b r : ℕ) : RegularBall b r ≃ {v : TreeVertex b // treeDepth v ≤ r} :=
  Equiv.ofBijective (fun s ↦ ⟨treeAddress b r s, treeAddress_depth_le b r s⟩)
    ⟨fun _ _ h ↦ treeAddress_injective b r (congrArg Subtype.val h),
      fun v ↦ by
        obtain ⟨s, h⟩ := treeAddress_complete b r v.val v.property
        exact ⟨s, Subtype.ext h⟩⟩

theorem tree_finite_subset_fits (b : ℕ) (S : Finset (TreeVertex b)) :
    ∃ (r : ℕ) (e : S ↪ RegularBall b r), ∀ v : S, treeAddress b r (e v) = v.val := by
  let r := S.sup treeDepth
  let g (v : S) : {x : TreeVertex b // treeDepth x ≤ r} := ⟨v.val, le_sup v.property⟩
  let e : S ↪ RegularBall b r :=
    ⟨fun v ↦ (treeBallEquiv b r).symm (g v),
      fun x y h ↦ by
        have hg : g x = g y := (treeBallEquiv b r).symm.injective h
        exact Subtype.ext (congrArg (fun z : {v : TreeVertex b // treeDepth v ≤ r} ↦ z.val) hg)⟩
  refine ⟨r, e, fun v ↦ ?_⟩
  exact congrArg Subtype.val ((treeBallEquiv b r).apply_symm_apply (g v))

end Ising
