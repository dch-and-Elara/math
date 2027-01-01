import Wild.Transport
import Wild.Monomial
import Weights.FieldChange
import Weights.MainReduction

noncomputable section
namespace Wild.Grading
open Module MvPolynomial
def labels (k G : Type*) [Field k] [AddCommGroup G] [Fintype G] :
    Labels (base k G) (Q k G) G where
  u := basis k G
  add g h := by
    obtain ⟨a,ha⟩ := factor ((symbol_deg k g).mul (symbol_deg k h))
    refine ⟨a,?_,by simpa [basis] using ha⟩
    rintro rfl
    rw [zero_smul] at ha
    exact mul_ne_zero (symbol_ne k _) (symbol_ne k _) ha
  unit := by
    refine ⟨(⟨_,symbol_deg k (0:G)⟩ : base k G)⁻¹,inv_ne_zero ?_,?_⟩
    · intro h
      exact symbol_ne k (0:G) (congrArg Subtype.val h)
    · simp only [basis, Basis.coe_mk]
      exact (inv_mul_cancel₀ (symbol_ne k (0:G))).symm
end Wild.Grading

namespace Journal.Weights
open Wild.Grading
variable {K E G : Type*} [Field K] [AddCommGroup G] [Finite E] {r : ℕ}

theorem finite_single_all_fields [Finite G] (v : E → Fin (r + 1) → K) (w : E → G)
    (ha : Aperiodic (singleBasisSums v w)) :
    1 + fibreRankSum v (singletonLists w) ≤ (singleBasisSums v w).ncard + (r + 1) := by
  let := Fintype.ofFinite G
  let : Algebra K (base K G) := (constants K G).toAlgebra
  let : Infinite (base K G) := infiniteBase K G
  let v' := extendColumn (L := base K G) v
  have hs : singleBasisSums v' w = singleBasisSums v w := singleBasisSums_extend v w
  have hf : fibreRankSum v' (singletonLists w) = fibreRankSum v (singletonLists w) :=
    fibreRankSum_extend v _
  rw [← hs,← hf]
  exact (labels K G).bound v' w (Nat.succ_pos r) (hs.symm ▸ ha)

/-- The list-weight bound over every representing field and every abelian label group. -/
theorem schrijverSeymour_all_fields (v : E → Fin r → K) (W : E → Set G)
    (hb : ∃ b, IsColumnBasis v b) (hfin : ∀ e, (W e).Finite) (hne : ∀ e, (W e).Nonempty) :
    BasisWeightBound v W := by
  cases r with
  | zero => exact basisWeightBound_rank_zero v W
  | succ r =>
    obtain ⟨B, hB, hBfin, hEfin, w, _, ha, _, hc, hf⟩ := finite_list_reduction v W
      (Nat.succ_pos r) hb hfin hne Nat.one_pos (noOneTorsion _)
    exact basisWeightBound_of_reduced v W w hc hf
      (finite_single_all_fields (survivingColumns v W) w ha)

#print axioms schrijverSeymour_all_fields
end Journal.Weights
