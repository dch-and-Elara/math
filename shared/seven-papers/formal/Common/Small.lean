import Forests.Assembly

namespace Journal.Forests.Small

open LabelledGraph BigOperators

/-- The two rows of Proposition 8, in their published label order. -/
def G : LabelledGraph (Fin 8) (Fin 13) :=
  ⟨fun e => (#[ (3,7), (3,0), (0,1), (7,5), (4,0), (4,5), (6,1),
       (1,2), (0,6), (3,5), (7,2), (0,5), (2,6) ] : Array (Fin 8 × Fin 8))[e.val]!⟩

def H : LabelledGraph (Fin 8) (Fin 13) :=
  ⟨fun e => (#[ (6,4), (7,1), (0,3), (7,0), (4,5), (3,4), (1,0),
       (0,6), (2,6), (2,0), (1,2), (5,6), (2,3) ] : Array (Fin 8 × Fin 8))[e.val]!⟩

def bit {m : Nat} (mask : Nat) (e : Fin m) : Bool := mask.testBit e.val

theorem rows_simple : G.Simple ∧ H.Simple := by
  change ((∀ e, (G.ends e).1 ≠ (G.ends e).2) ∧
    (∀ e f, (G.ends e = G.ends f ∨ G.ends e = Prod.swap (G.ends f)) → e = f)) ∧
    ((∀ e, (H.ends e).1 ≠ (H.ends e).2) ∧
    (∀ e f, (H.ends e = H.ends f ∨ H.ends e = Prod.swap (H.ends f)) → e = f))
  decide

#print axioms rows_simple

end Journal.Forests.Small
