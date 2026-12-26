import Blocks.Damage
import Forests.Split

namespace Journal.Blocks

open Journal.Forests

def forestVertex : Vertex → Option (Fin 3)
  | .v1 => some 0
  | .v2 => some 1
  | .v3 => some 2
  | .v4 => none

def forestGroup : Matching → Fin 3
  | .j1 => 2
  | .j2 => 1
  | .j3 => 0

def EdgeType.isSpoke : EdgeType → Bool
  | .e12 | .e13 | .e23 => false
  | .e34 | .e24 | .e14 => true

/-- The zero index in a Forests pair is the triangle edge. The positive
indices are the spoke copies, starting at one. -/
def copyToForest {k : Nat} (hk : 2 ≤ k) (e : Label k) : BlockLabel k :=
  (forestGroup e.1.matching,
   ⟨if e.1.isSpoke then e.2.val + 1 else 0, by
     rcases e with ⟨edge, j⟩
     have hj := j.isLt
     cases edge <;> simp [EdgeType.isSpoke, multiplicity] at hj ⊢ <;> omega⟩)

theorem copyToForest_injective {k : Nat} (hk : 2 ≤ k) {a b : Label k}
    (h : copyToForest hk a = copyToForest hk b) : a = b := by
  rcases a with ⟨a, i⟩
  rcases b with ⟨b, j⟩
  have hg := congrArg (fun e : BlockLabel k => e.1.val) h
  have hc := congrArg (fun e : BlockLabel k => e.2.val) h
  have hi := i.isLt
  have hj := j.isLt
  have ht : a = b := by
    cases a <;> cases b <;>
      simp [copyToForest, EdgeType.matching, forestGroup, EdgeType.isSpoke, multiplicity]
        at hg hc hi hj ⊢ <;> omega
  subst b
  have hv : i.val = j.val := by
    cases a <;>
      simp [copyToForest, EdgeType.isSpoke, multiplicity] at hc hi hj ⊢ <;> omega
  rw [Fin.ext hv]

private theorem forestGroup_cases : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide

theorem copyToForest_surjective {k : Nat} (hk : 2 ≤ k) (f : BlockLabel k) :
    ∃ e, copyToForest hk e = f := by
  rcases f with ⟨i, j⟩
  have hj := j.isLt
  by_cases hz : j.val = 0
  · rcases forestGroup_cases i with rfl | rfl | rfl
    · exact ⟨⟨.e23, ⟨0, Nat.zero_lt_one⟩⟩, Prod.ext rfl (Fin.ext hz.symm)⟩
    · exact ⟨⟨.e13, ⟨0, Nat.zero_lt_one⟩⟩, Prod.ext rfl (Fin.ext hz.symm)⟩
    · exact ⟨⟨.e12, ⟨0, Nat.zero_lt_one⟩⟩, Prod.ext rfl (Fin.ext hz.symm)⟩
  · have hs : j.val - 1 < k - 1 := by omega
    rcases forestGroup_cases i with rfl | rfl | rfl
    · refine ⟨⟨.e14, ⟨j.val - 1, hs⟩⟩, Prod.ext rfl (Fin.ext ?_)⟩
      change j.val - 1 + 1 = j.val
      omega
    · refine ⟨⟨.e24, ⟨j.val - 1, hs⟩⟩, Prod.ext rfl (Fin.ext ?_)⟩
      change j.val - 1 + 1 = j.val
      omega
    · refine ⟨⟨.e34, ⟨j.val - 1, hs⟩⟩, Prod.ext rfl (Fin.ext ?_)⟩
      change j.val - 1 + 1 = j.val
      omega

theorem blockG_ends {k : Nat} (hk : 2 ≤ k) (e : Label k) :
    let actual := (blockG k).ends (copyToForest hk e)
    let expected := Prod.map forestVertex forestVertex (gEnds e)
    actual = expected ∨ actual = expected.swap := by
  rcases e with ⟨edge, j⟩
  cases edge <;>
    simp [copyToForest, blockG, EdgeType.matching, forestGroup, EdgeType.isSpoke,
      gEnds, EdgeType.ends, forestVertex, nextLeaf, prevLeaf, Prod.swap]

theorem blockH_ends {k : Nat} (hk : 2 ≤ k) (e : Label k) :
    (blockH k).ends (copyToForest hk e) =
      (Prod.map (Option.map forestGroup) (Option.map forestGroup) (hEnds e)).swap := rfl

def fromSplitColouring {k t : Nat} (hk : 2 ≤ k) (colour : SplitLabel k t → Fin k) :
    BlockColouring k t :=
  fun b e => colour (b, copyToForest hk e)

#print axioms Journal.Blocks.copyToForest_injective
#print axioms Journal.Blocks.copyToForest_surjective
#print axioms Journal.Blocks.blockG_ends
#print axioms Journal.Blocks.blockH_ends

end Journal.Blocks
