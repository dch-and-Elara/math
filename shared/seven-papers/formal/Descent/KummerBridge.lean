import Descent.Kernel
import Tower.Kummer
import Mathlib.GroupTheory.Coset.Card
import Mathlib.GroupTheory.QuotientGroup.Basic

namespace Seven.Descent

def twoSubgroup (A : Type*) [AddCommGroup A] : AddSubgroup A where
  carrier := {x | (2 : ℕ) • x = 0}
  zero_mem' := smul_zero _
  add_mem' hx hy := by simp only [Set.mem_ofPred_eq, smul_add] at *; rw [hx,hy,add_zero]
  neg_mem' hx := by simp only [Set.mem_ofPred_eq, smul_neg] at *; rw [hx,neg_zero]

/-- The cardinality consequence of an exact sequence with the indicated
    finite matrix kernel. The maps are the inputs to this generic lemma. -/
theorem kummerCount_of_exact_matrix {A Q Sel : Type} [AddCommGroup A]
    [AddCommGroup Q] [AddCommGroup Sel] [Fintype (Seven.Tower.Two A)]
    (r : ℕ) (columns : List ℕ)
    (i : Q →+ Sel) (δ : Sel →+ twoSubgroup A)
    (hi : Function.Injective i) (hδ : Function.Surjective δ) (hex : i.range = δ.ker)
    (hQ : Nat.card Q = 2^(r+1)) (hSel : Sel ≃ Solutions columns 0) :
    Seven.Tower.KummerCount A r (Seven.Tower.Matrix.ways columns 0) := by
  have e : Q ≃ i.range := Equiv.ofBijective i.rangeRestrict
    ⟨fun _ _ h => hi (congrArg Subtype.val h), i.rangeRestrict_surjective⟩
  have hker : Nat.card δ.ker = 2^(r+1) := by
    rw [← hex, ← Nat.card_congr e, hQ]
  have hquot : Nat.card (Sel ⧸ δ.ker) = Fintype.card (Seven.Tower.Two A) := by
    rw [Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective δ hδ).toEquiv]
    change Nat.card (Seven.Tower.Two A) = _
    rw [Nat.card_eq_fintype_card]
  rw [Seven.Tower.KummerCount, ← card_solutions, ← Nat.card_eq_fintype_card,
    ← Nat.card_congr hSel, δ.ker.card_eq_card_quotient_mul_card_addSubgroup,
    hquot, hker, mul_comm]

end Seven.Descent


