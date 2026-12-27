import Common.SmallWitness
import Common.SmallExclusion
import Common.Numbering
import Mathlib.Logic.Equiv.Fin.Basic

namespace Journal.Forests.Small

open LabelledGraph

theorem rows_exact : G.ExactColouring H 3 :=
  ⟨rows_three, fun c hc => by
    by_contra h
    exact rows_not_two (colouring_pad hc (by omega))⟩

def vertexNumber : EarVertex (Fin 8) (Fin 8) ≃ Fin 18 :=
  (Equiv.sumCongr finSumFinEquiv (Equiv.refl _)).trans finSumFinEquiv

private def endNumber : Bool ≃ Fin 2 where
  toFun b := if b then 1 else 0
  invFun i := i = 1
  left_inv b := by cases b <;> decide
  right_inv i := by
    have h : i = 0 ∨ i = 1 := by omega
    rcases h with rfl | rfl <;> decide

def earNumber : Fin 2 × Bool ≃ Fin 4 :=
  (Equiv.prodCongr (Equiv.refl _) endNumber).trans finProdFinEquiv

def labelNumber : EarLabel (Fin 13) ≃ Fin 30 :=
  (Equiv.sumCongr finSumFinEquiv earNumber).trans finSumFinEquiv

def terminal : Fin 2 → Fin 8 := Fin.castLE (by decide)

def assembled (A B : LabelledGraph (Fin 8) (Fin 13)) :=
  Numbering.rename (glue A B terminal terminal) vertexNumber labelNumber

/-- The numeric construction in the final certificate of the manuscript. -/
def joinRows (A B : LabelledGraph (Fin 8) (Fin 13)) : LabelledGraph (Fin 18) (Fin 30) where
  ends e :=
    if h : e.val < 13 then Prod.map (Fin.castLE (by decide)) (Fin.castLE (by decide)) (A.ends ⟨e.val, h⟩)
    else if h' : e.val < 26 then
      let p := B.ends ⟨e.val - 13, by omega⟩
      (⟨p.1.val + 8, by omega⟩, ⟨p.2.val + 8, by omega⟩)
    else (#[ (0,16), (16,8), (1,17), (17,9) ] : Array (Fin 18 × Fin 18))[e.val - 26]!

abbrev finalG := joinRows G H
abbrev finalH := joinRows H G

private theorem numbered :
    (∀ e, (assembled G H).ends e = finalG.ends e) ∧
    (∀ e, (assembled H G).ends e = finalH.ends e) := by decide

theorem finalG_numbered : assembled G H = finalG := by
  unfold assembled finalG
  exact congrArg LabelledGraph.mk (funext numbered.1)

theorem finalH_numbered : assembled H G = finalH := by
  unfold assembled finalH
  exact congrArg LabelledGraph.mk (funext numbered.2)

theorem final_simple : finalG.Simple ∧ finalH.Simple := by
  rw [← finalG_numbered, ← finalH_numbered]
  exact ⟨Numbering.simple _ _ _ (glue_simple rows_simple.1 rows_simple.2),
    Numbering.simple _ _ _ (glue_simple rows_simple.2 rows_simple.1)⟩

theorem final_twoConnected : finalG.TwoConnected ∧ finalH.TwoConnected := by
  rw [← finalG_numbered, ← finalH_numbered]
  have ht : terminal 0 ≠ terminal 1 := by decide
  exact ⟨Numbering.twoConnected _ _ _ (glue_twoConnected rows_twoConnected.1 rows_twoConnected.2 ht ht),
    Numbering.twoConnected _ _ _ (glue_twoConnected rows_twoConnected.2 rows_twoConnected.1 ht ht)⟩

/-- Swap the two old vertex sets and fix the two new vertices. -/
def swapNumbered (u : Fin 18) : Fin 18 :=
  vertexNumber (swapVertex (vertexNumber.symm u))

theorem swapNumbered_values : ∀ u : Fin 18, (swapNumbered u).val =
    (if u.val < 8 then u.val + 8 else if u.val < 16 then u.val - 8 else u.val) := by decide

theorem final_isomorphic : UnderlyingIso finalG finalH := by
  rw [← finalG_numbered, ← finalH_numbered]
  exact Numbering.underlyingIso _ _ _ _ _ (glue_underlyingIso G H terminal terminal)

theorem final_common : finalG.ExactColouring finalH 3 := by
  rw [← finalG_numbered, ← finalH_numbered]
  exact Numbering.exactColouring _ _ _ _ _ (glue_exactColouring (by decide) rows_exact)

theorem final_not_two : ¬ finalG.Colouring finalH 2 :=
  fun h => (by decide : ¬ 3 ≤ 2) (final_common.2 2 h)

theorem final_individual : finalG.ExactColouring finalG 2 ∧ finalH.ExactColouring finalH 2 := by
  rw [← finalG_numbered, ← finalH_numbered]
  exact ⟨Numbering.exactColouring _ _ _ _ _
      (glue_individual_exact (by decide) rows_individual.1 rows_individual.2.1),
    Numbering.exactColouring _ _ _ _ _
      (glue_individual_exact (by decide) rows_individual.2 rows_individual.1.1)⟩

theorem final_fractional : FractionalExact finalG finalH (13 / 7 : ℝ) := by
  rw [← finalG_numbered, ← finalH_numbered]
  exact Numbering.fractionalExact _ _ _ _ _ (glue_fractionalExact _ (by norm_num) rows_fractional)

#print axioms final_not_two
#print axioms final_individual
#print axioms final_fractional

end Journal.Forests.Small
