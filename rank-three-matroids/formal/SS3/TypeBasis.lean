import SS3.Lattice
import SS3.CoreContribution

open Set Journal.Weights

namespace SS3

variable {E G : Type*} [AddCommGroup G] [Finite E] [Finite G]

/-- A base realizing a partial `L`-point and containing an element whose periods
contain `P` has that property at every element, and no member's periods contain `L`. -/
theorem type_basis_of_partial_sum {M : Matroid E} {W : E → Set G} (hb : Bad M W)
    {L P : AddSubgroup G} (hl : LeastLow M W L) (hp : MinimalNarrow M W P)
    {e : E} (heP : P ≤ periods (W e)) {z : G} (hz : z ∈ sums M W \ core L (sums M W))
    {B : Finset E} (hB : M.IsBase (B : Set E)) (heB : e ∈ B)
    {f : E → G} (hf : ∀ i ∈ B, f i ∈ W i) (hsum : ∑ i ∈ B, f i = z) :
    ∀ i ∈ B, P ≤ periods (W i) ∧ ¬ L ≤ periods (W i) := by
  intro i hi
  have houtside : (∑ j ∈ B, f j) ∉ core L (sums M W) := fun hc => hz.2 (hsum ▸ hc)
  constructor
  · by_contra hn
    have hactual : Actual M W (periods (W i)) := ⟨i, hB.indep.isNonloop_of_mem hi, rfl⟩
    have hjoin : L ≤ P ⊔ periods (W i) := hl.le_join hb hp hactual hn
    exact houtside (base_period_core_of_le hB hf heB hi heP le_rfl hjoin)
  · intro hLi
    exact houtside (base_period_core_of_le hB hf heB hi heP le_rfl (hLi.trans le_sup_right))

theorem type_basis {M : Matroid E} {W : E → Set G} (hb : Bad M W)
    {L P : AddSubgroup G} (hl : LeastLow M W L) (hp : MinimalNarrow M W P)
    {e : E} (he : M.IsNonloop e) (heP : P ≤ periods (W e)) (heL : ¬ L ≤ periods (W e)) :
    ∃ B : Finset E, M.IsBase (B : Set E) ∧ e ∈ B ∧
      ∀ i ∈ B, P ≤ periods (W i) ∧ ¬ L ≤ periods (W i) := by
  obtain ⟨B, hB, heB, f, hf, houtside⟩ := saturation_realization_basis M W hb.sat e he L heL
  have hz : (∑ i ∈ B, f i) ∈ sums M W \ core L (sums M W) :=
    ⟨⟨B, hB, f, hf, rfl⟩, houtside⟩
  exact ⟨B, hB, heB, type_basis_of_partial_sum hb hl hp heP hz hB heB hf rfl⟩

end SS3
