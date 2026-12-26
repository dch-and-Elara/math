import Forests.Graph

namespace Journal.ExtendEars

open Forests Forests.LabelledGraph

abbrev Label (E : Type) (m : Nat) := (E ⊕ E) ⊕ Fin m

def leftCopy {E : Type} {m : Nat} (e : E) : Label E m := .inl (.inl e)

def rightCopy {E : Type} {m : Nat} (e : E) : Label E m := .inl (.inr e)

variable {V W V' W' E : Type} {m : Nat}
variable {G : LabelledGraph V E} {H : LabelledGraph W E}
variable {G' : LabelledGraph V' (Label E m)} {H' : LabelledGraph W' (Label E m)}

/-- Exactly the two graph properties needed to transfer common covers. The
number `m` counts all the new labels, across both ears. -/
structure ForestExtension (G : LabelledGraph V E) (H : LabelledGraph W E)
    (G' : LabelledGraph V' (Label E m)) (H' : LabelledGraph W' (Label E m)) : Prop where
  extend : ∀ {s : Label E m → Prop}, G.CommonForest H (fun e => s (leftCopy e)) →
    G.CommonForest H (fun e => s (rightCopy e)) → (∃ j, ¬s (.inr j)) → G'.CommonForest H' s
  restrict_left : ∀ {s : Label E m → Prop}, G'.CommonForest H' s →
    G.CommonForest H (fun e => s (leftCopy e))

private def extendColour {c : Nat} (hc : 2 ≤ c) (col : E → Fin c) : Label E m → Fin c
  | .inl (.inl e) | .inl (.inr e) => col e
  | .inr j => if j.val = 0 then ⟨0, by omega⟩ else ⟨1, by omega⟩

private theorem extendColour_omits {c : Nat} (hm : 2 ≤ m) (hc : 2 ≤ c)
    (col : E → Fin c) (i : Fin c) : ∃ j : Fin m, extendColour hc col (.inr j) ≠ i := by
  by_cases hzero : i.val = 0
  · refine ⟨⟨1, by omega⟩, fun h => ?_⟩
    have hval := congrArg Fin.val h
    simp [extendColour, hzero] at hval
  · refine ⟨⟨0, by omega⟩, fun h => hzero ?_⟩
    simpa [extendColour] using (congrArg Fin.val h).symm

theorem ForestExtension.colouring_restrict (X : ForestExtension G H G' H') {c : Nat}
    (h : G'.Colouring H' c) : G.Colouring H c := by
  obtain ⟨col, hcol⟩ := h
  exact ⟨fun e => col (leftCopy e), fun i => X.restrict_left (hcol i)⟩

theorem ForestExtension.colouring_iff (X : ForestExtension G H G' H')
    (hm : 2 ≤ m) {c : Nat} (hc : 2 ≤ c) : G'.Colouring H' c ↔ G.Colouring H c := by
  refine ⟨X.colouring_restrict, ?_⟩
  rintro ⟨col, hcol⟩
  exact ⟨extendColour hc col, fun i => X.extend (hcol i) (hcol i) (extendColour_omits hm hc col i)⟩

theorem ForestExtension.exactColouring (X : ForestExtension G H G' H')
    (hm : 2 ≤ m) {c : Nat} (hc : 2 ≤ c) (h : G.ExactColouring H c) : G'.ExactColouring H' c :=
  ⟨(X.colouring_iff hm hc).2 h.1, fun n hn => h.2 n (X.colouring_restrict hn)⟩

#print axioms ForestExtension.colouring_restrict
#print axioms ForestExtension.colouring_iff
#print axioms ForestExtension.exactColouring

end Journal.ExtendEars
