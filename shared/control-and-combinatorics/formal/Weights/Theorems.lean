import Weights.MainReduction
import Weights.AlgebraSplit
import Weights.FieldChange
import Determinant.BaseChange
import Determinant.Transfer

namespace Journal.Weights

open Set

variable {K E G : Type*} [Field K] [AddCommGroup G] [Finite E] {r : ℕ}

/-- The finite aperiodic singleton inequality in every characteristic in which
    the finite weight group has nonzero order in the representing field. -/
theorem finite_single_aperiodic_bound [Finite G] (v : E → Fin (r + 1) → K) (w : E → G)
    (hb : ∃ b, IsColumnBasis v b) (ha : Aperiodic (singleBasisSums v w))
    (hc : (Nat.card G : K) ≠ 0) :
    1 + fibreRankSum v (singletonLists w) ≤ (singleBasisSums v w).ncard + (r + 1) := by
  classical
  let L := AlgebraicClosure K
  let vL := extendColumn (L := L) v
  have hcL : (Nat.card G : L) ≠ 0 := by
    rw [← map_natCast (algebraMap K L), map_ne_zero_iff _ (algebraMap K L).injective]
    exact hc
  let φ := splitWeightAlgebra_of_card_ne_zero L G hcL
  let : Fintype G := Fintype.ofFinite G
  let : Finite (Characters L G) := by
    let : NeZero (Monoid.exponent (Multiplicative G) : L) :=
      ⟨exponent_cast_ne_zero_of_card_cast_ne_zero L G hcL⟩
    let e := (CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity (Multiplicative G) L).some
    exact Finite.of_equiv (Multiplicative G) e.toEquiv.symm
  let : Fintype (Characters L G) := Fintype.ofFinite _
  have hs : singleBasisSums vL w = singleBasisSums v w := singleBasisSums_extend v w
  have hrank : fibreRankSum vL (singletonLists w) = fibreRankSum v (singletonLists w) :=
    fibreRankSum_extend v _
  obtain ⟨b, hb⟩ := hb
  have hbL : IsColumnBasis vL b := (isColumnBasis_extend_iff v b).mpr hb
  have hsurj := splitWeightedSpace_coordinate_surjective φ vL w hbL
  have hscalar := scalar_stabilizer_splitWeightedSpace φ vL w (hs.symm ▸ ha)
  have h := Journal.Determinant.split_determinant_space_dimension_all_fields
    (splitWeightedSpace φ vL w) hsurj hscalar
  rw [finrank_splitWeightedSpace φ vL w, finrank_detSpace_splitWeightedSpace φ vL w, hs, hrank] at h
  simpa only [Nat.add_comm 1] using h

/-- Schrijver–Seymour with finite nonempty weight lists, for every finite
    characteristic-zero matrix representation and every abelian weight group. -/
theorem schrijverSeymour_charZero [CharZero K] (v : E → Fin r → K) (W : E → Set G)
    (hb : ∃ b, IsColumnBasis v b) (hfin : ∀ e, (W e).Finite) (hne : ∀ e, (W e).Nonempty) :
    BasisWeightBound v W := by
  cases r with
  | zero => exact basisWeightBound_rank_zero v W
  | succ r =>
    obtain ⟨B, hB, hBfin, hEfin, w, hb', ha, _, hc, hf⟩ := finite_list_reduction v W
      (Nat.succ_pos r) hb hfin hne Nat.one_pos (noOneTorsion _)
    have hcard : (Nat.card B : K) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
    exact basisWeightBound_of_reduced v W w hc hf
      (finite_single_aperiodic_bound (survivingColumns v W) w hb' ha hcard)

/-- Schrijver–Seymour in prime characteristic, with the exact tame hypothesis
    on differences of nonloop labels in the sum-stabilizer quotient. The
    rank-zero case requires no condition on the labels. -/
theorem schrijverSeymour_tame_charP {p : ℕ} (hp : p.Prime) [CharP K p]
    (v : E → Fin r → K) (W : E → Set G) (hb : ∃ b, IsColumnBasis v b)
    (hfin : ∀ e, (W e).Finite) (hne : ∀ e, (W e).Nonempty)
    (ht : 0 < r → TameAfterQuotient p v W) : BasisWeightBound v W := by
  cases r with
  | zero => exact basisWeightBound_rank_zero v W
  | succ r =>
    obtain ⟨B, hB, hBfin, hEfin, w, hb', ha, htB, hc, hf⟩ := finite_list_reduction v W
      (Nat.succ_pos r) hb hfin hne hp.pos (ht (Nat.succ_pos r))
    have hcard : (Nat.card B : K) ≠ 0 := fun he =>
      prime_not_dvd_card_of_noNTorsion hp htB ((CharP.cast_eq_zero_iff K p _).mp he)
    exact basisWeightBound_of_reduced v W w hc hf
      (finite_single_aperiodic_bound (survivingColumns v W) w hb' ha hcard)

end Journal.Weights

#print axioms Journal.Weights.finite_single_aperiodic_bound
#print axioms Journal.Weights.schrijverSeymour_charZero
#print axioms Journal.Weights.schrijverSeymour_tame_charP
