import Forests.Graph

namespace Journal.LongEars

open Journal.Forests

abbrev EarLabel (E : Type) (L : Nat) := (E ⊕ E) ⊕ Fin (2 * L)
abbrev EarVertex (V W : Type) (L : Nat) := (V ⊕ W) ⊕ Fin (2 * L - 2)

def leftVertex (v : V) : EarVertex V W L := .inl (.inl v)
def rightVertex (w : W) : EarVertex V W L := .inl (.inr w)
def leftLabel (e : E) : EarLabel E L := .inl (.inl e)
def rightLabel (e : E) : EarLabel E L := .inl (.inr e)

def shortLabel (L : Nat) (hl : 1 ≤ L) : EarLabel E L := .inr ⟨0, by omega⟩

def longLabel (j : Fin (2 * L - 1)) : EarLabel E L :=
  .inr ⟨j.val + 1, by omega⟩

/-- The path of length 2L−1 runs from the second left terminal to the
second right terminal. Indices past the path are sent to its right end. -/
def pathVertex (g : Fin 2 → V) (h : Fin 2 → W) (L j : Nat) : EarVertex V W L :=
  if hj₀ : j = 0 then leftVertex (g 1)
  else if hj : j < 2 * L - 1 then .inr ⟨j - 1, by omega⟩
  else rightVertex (h 1)

set_option linter.unusedVariables false in
/-- One edge joins the first pair of terminals. A disjoint path of length
2L−1 joins the second pair. -/
def glue (G : LabelledGraph V E) (H : LabelledGraph W E)
    (g : Fin 2 → V) (h : Fin 2 → W) (L : Nat) (hl : 1 ≤ L) :
    LabelledGraph (EarVertex V W L) (EarLabel E L) where
  ends
    | .inl (.inl e) => Prod.map leftVertex leftVertex (G.ends e)
    | .inl (.inr e) => Prod.map rightVertex rightVertex (H.ends e)
    | .inr j =>
      if j.val = 0 then (leftVertex (g 0), rightVertex (h 0))
      else (pathVertex g h L (j.val - 1), pathVertex g h L j.val)

@[simp] theorem glue_ends_left (G : LabelledGraph V E) (H : LabelledGraph W E)
    (g : Fin 2 → V) (h : Fin 2 → W) (L : Nat) (hl : 1 ≤ L) (e : E) :
    (glue G H g h L hl).ends (leftLabel e) = Prod.map leftVertex leftVertex (G.ends e) :=
  rfl

@[simp] theorem glue_ends_right (G : LabelledGraph V E) (H : LabelledGraph W E)
    (g : Fin 2 → V) (h : Fin 2 → W) (L : Nat) (hl : 1 ≤ L) (e : E) :
    (glue G H g h L hl).ends (rightLabel e) = Prod.map rightVertex rightVertex (H.ends e) :=
  rfl

@[simp] theorem glue_ends_short (G : LabelledGraph V E) (H : LabelledGraph W E)
    (g : Fin 2 → V) (h : Fin 2 → W) (L : Nat) (hl : 1 ≤ L) :
    (glue G H g h L hl).ends (shortLabel L hl) = (leftVertex (g 0), rightVertex (h 0)) :=
  rfl

@[simp] theorem glue_ends_long (G : LabelledGraph V E) (H : LabelledGraph W E)
    (g : Fin 2 → V) (h : Fin 2 → W) (L : Nat) (hl : 1 ≤ L) (j : Fin (2 * L - 1)) :
    (glue G H g h L hl).ends (longLabel j) =
      (pathVertex g h L j.val, pathVertex g h L (j.val + 1)) := by
  simp [glue, longLabel]

end Journal.LongEars
