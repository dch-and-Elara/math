import Forests.Colouring

namespace Journal.Forests

def mate (i : Fin 3) : Fin 3 := if i = 1 then 0 else 1

def special (i : Fin 3) (e : BlockLabel k) : Prop :=
  e.1 = i ∨ (e.1 = mate i ∧ e.2.val = 1) ∨ (e.1 ≠ i ∧ e.1 ≠ mate i ∧ e.2.val = 0)

end Journal.Forests
