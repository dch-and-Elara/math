import Common.Certificate

namespace Journal.Forests.Small

open LabelledGraph

/-- Proposition 8 for the numeric endpoint rows in the manuscript. -/
structure Proposition8 : Prop where
  vertex_count : Fintype.card (Fin 18) = 18
  label_count : Fintype.card (Fin 30) = 30
  simple : finalG.Simple ∧ finalH.Simple
  two_connected : finalG.TwoConnected ∧ finalH.TwoConnected
  same_underlying_graph : UnderlyingIso finalG finalH
  individual : finalG.ExactColouring finalG 2 ∧ finalH.ExactColouring finalH 2
  common_integer : finalG.ExactColouring finalH 3
  common_fractional : FractionalExact finalG finalH (13 / 7 : ℝ)

theorem proposition8 : Proposition8 where
  vertex_count := Fintype.card_fin 18
  label_count := Fintype.card_fin 30
  simple := final_simple
  two_connected := final_twoConnected
  same_underlying_graph := final_isomorphic
  individual := final_individual
  common_integer := final_common
  common_fractional := ⟨⟨Round, inferInstance, liftedCover, liftedCover_cost⟩, final_fractional.2⟩

#print axioms proposition8
#print axioms final_common
#print axioms final_not_two
#print axioms final_individual
#print axioms final_fractional
#print axioms lifted_spanning_trees
#print axioms lifted_multiplicity
#print axioms liftedCover_cost
#print axioms liftedCover_optimal

end Journal.Forests.Small
