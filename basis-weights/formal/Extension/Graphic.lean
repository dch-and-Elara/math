import Extension.GraphicRank
import Extension.LinearMatroid

/-! The rational incidence matroid and its spanning-tree basis criterion. -/

open Set
open scoped Classical

namespace SS3

variable {E V : Type*} [Finite E] [Finite V]

private noncomputable def incidenceCoordinates (V : Type*) [Finite V] :
    (V → ℚ) ≃ₗ[ℚ] (Fin (Nat.card V) → ℚ) := by
  let := Fintype.ofFinite V
  exact LinearEquiv.funCongrLeft ℚ ℚ (Fintype.equivFinOfCardEq Nat.card_eq_fintype_card.symm).symm

/-- The matroid on the edge indices represented by the rational incidence columns. -/
noncomputable def graphicMatroid (a b : E → V) : Matroid E :=
  colMat (incidenceCoordinates V ∘ incidenceColumn ℚ a b)

@[simp] theorem graphicMatroid_ground (a b : E → V) : (graphicMatroid a b).E = univ := rfl

theorem graphicMatroid_linearModel (a b : E → V) : LinearModel (graphicMatroid a b) ℚ :=
  colMat_linearModel _

theorem graphicMatroid_indep_iff_columns (a b : E → V) (S : Set E) :
    (graphicMatroid a b).Indep S ↔ LinearIndepOn ℚ (incidenceColumn ℚ a b) S := by
  rw [graphicMatroid, colMat_indep_iff]
  let f := incidenceCoordinates V
  exact ⟨fun h => h.of_comp f.toLinearMap, fun h => h.map_injOn f.toLinearMap f.injective.injOn⟩

/-- The rank in the rational incidence matroid equals the incidence matrix rank. -/
theorem graphicMatroid_rk_eq_incidenceMatrix_rank (a b : E → V) (S : Set E) :
    rk (graphicMatroid a b) S = (incidenceMatrix ℚ a b S).rank := by
  rw [graphicMatroid, colMat_rk, Set.image_comp, Submodule.span_image_linearEquiv,
    LinearEquiv.finrank_map_eq, incidenceColumn_finrank_span, incidenceMatrix_rank]

theorem graphicMatroid_rk (a b : E → V) (S : Set E) :
    rk (graphicMatroid a b) S = Nat.card V - incidenceComponentCount a b S := by
  rw [graphicMatroid_rk_eq_incidenceMatrix_rank, incidenceMatrix_rank]

private theorem isBase_iff_rk_eq_ncard_and_rank (M : Matroid E) (S : Set E) :
    M.IsBase S ↔ rk M S = S.ncard ∧ rk M S = rank M := by
  have hr : ((rk M S : ℕ) : ℕ∞) = M.eRk S := ENat.natCast_toNat (M.isRkFinite_set S).eRk_lt_top.ne
  have hn : (S.ncard : ℕ∞) = S.encard := ENat.natCast_toNat (Set.toFinite S).encard_lt_top.ne
  have ht : (rank M : ℕ∞) = M.eRank := ENat.natCast_toNat (Matroid.eRank_lt_top_iff.2 inferInstance).ne
  rw [← ENat.natCast_inj (a := rk M S) (b := S.ncard),
    ← ENat.natCast_inj (a := rk M S) (b := rank M), hr, hn, ht]
  refine ⟨fun h => ⟨h.indep.eRk_eq_encard, h.eRk_eq_eRank⟩, fun ⟨hi, hfull⟩ => ?_⟩
  exact ((Matroid.indep_iff_eRk_eq_encard_of_finite (Set.toFinite S)).2 hi).isBase_of_eRk_ge
    (Set.toFinite S) hfull.ge

/-- A base has as many edges as its column rank, and spans all the incidence columns. -/
theorem graphicMatroid_isBase_iff_rank (a b : E → V) (S : Set E) :
    (graphicMatroid a b).IsBase S ↔
      (incidenceMatrix ℚ a b S).rank = S.ncard ∧
        (incidenceMatrix ℚ a b S).rank = (incidenceMatrix ℚ a b univ).rank := by
  rw [isBase_iff_rk_eq_ncard_and_rank, ← graphicMatroid_rk_eq_incidenceMatrix_rank,
    ← graphicMatroid_rk_eq_incidenceMatrix_rank]
  simp only [rk, Matroid.eRk_univ_eq, rank]

/-- For a connected full graph, bases are exactly the connected selections of `|V| - 1` edges. -/
theorem graphicMatroid_isBase_iff_spanningTree [Nonempty V] (a b : E → V) (S : Set E)
    (hconn : IncidenceConnected a b univ) :
    (graphicMatroid a b).IsBase S ↔ S.ncard = Nat.card V - 1 ∧ IncidenceConnected a b S := by
  rw [graphicMatroid_isBase_iff_rank,
    (incidenceMatrix_rank_eq_card_sub_one_iff ℚ a b univ).2 hconn,
    ← incidenceMatrix_rank_eq_card_sub_one_iff ℚ a b S]
  exact ⟨fun ⟨hcard, hr⟩ => ⟨hcard.symm.trans hr, hr⟩,
    fun ⟨hcard, hr⟩ => ⟨hr.trans hcard.symm, hr⟩⟩

/-- A base of size `|V| - 1` is a spanning tree, even without a connectivity premise. -/
theorem graphicMatroid_isBase_card_iff_spanningTree [Nonempty V] (a b : E → V) (S : Set E) :
    (graphicMatroid a b).IsBase S ∧ S.ncard = Nat.card V - 1 ↔
      S.ncard = Nat.card V - 1 ∧ IncidenceConnected a b S := by
  constructor
  · rintro ⟨hB, hcard⟩
    exact ⟨hcard, (incidenceMatrix_rank_eq_card_sub_one_iff ℚ a b S).1
      (((graphicMatroid_isBase_iff_rank a b S).1 hB).1.trans hcard)⟩
  · rintro ⟨hcard, hconn⟩
    exact ⟨(graphicMatroid_isBase_iff_spanningTree a b S (hconn.mono (subset_univ S))).2
      ⟨hcard, hconn⟩, hcard⟩

/-- The spanning-tree basis criterion written using cuts. -/
theorem graphicMatroid_isBase_iff_cuts [Nonempty V] (a b : E → V) (S : Set E)
    (hconn : IncidenceConnected a b univ) :
    (graphicMatroid a b).IsBase S ↔ S.ncard = Nat.card V - 1 ∧
      ∀ U : Set V, U.Nonempty → Uᶜ.Nonempty →
        ∃ e ∈ S, (a e ∈ U ∧ b e ∉ U) ∨ (b e ∈ U ∧ a e ∉ U) := by
  rw [graphicMatroid_isBase_iff_spanningTree a b S hconn, incidenceConnected_iff_cuts]

end SS3
