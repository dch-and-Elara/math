import Weights.Reduction

namespace Journal.Weights

open Set

variable {K E G : Type*} [Field K] [AddCommGroup G] {r : ℕ}

abbrev sumQuotient (v : E → Fin r → K) (W : E → Set G) := periodQuotient (basisSums v W)

abbrev quotientLists (v : E → Fin r → K) (W : E → Set G) := projectedLists (sumQuotient v W) W

/-- The original multiple-weight inequality, with the rank term moved to the
    left of the cardinality bound so that natural-number subtraction is unnecessary. -/
def BasisWeightBound (v : E → Fin r → K) (W : E → Set G) : Prop :=
  let S := basisSums v W
  let H := periods S
  Nat.card H * (1 + fibreRankSum v (quotientLists v W)) ≤ S.ncard + Nat.card H * r

/-- The positive-characteristic hypothesis in the addendum, on nonloop labels
    after quotienting by the full sum stabilizer. -/
def TameAfterQuotient (p : ℕ) (v : E → Fin r → K) (W : E → Set G) : Prop :=
  NoNTorsion p (differenceGroup (effectiveLabels v (quotientLists v W)))

theorem basisWeightBound_rank_zero (v : E → Fin 0 → K) (W : E → Set G) : BasisWeightBound v W := by
  let q := sumQuotient v W
  have hsingle : (sumQuotient v W '' basisSums v W).ncard = 1 := by
    exact (congrArg (fun T : Set G => (q '' T).ncard) (basisSums_rank_zero v W)).trans
      (by rw [Set.image_singleton, Set.ncard_singleton])
  have hc := ncard_eq_card_periods_mul (basisSums v W)
  change (basisSums v W).ncard = Nat.card (periods (basisSums v W)) *
    (sumQuotient v W '' basisSums v W).ncard at hc
  rw [hsingle, Nat.mul_one] at hc
  dsimp only [BasisWeightBound]
  simp only [fibreRankSum_rank_zero, Nat.add_zero, Nat.mul_one, Nat.mul_zero, hc, le_refl]

abbrev SurvivingCopies (v : E → Fin r → K) (W : E → Set G) :=
  Nonloop (fun c : Copy (quotientLists v W) => v c.1)

abbrev survivingColumns (v : E → Fin r → K) (W : E → Set G) : SurvivingCopies v W → Fin r → K :=
  fun c => v c.val.1

/-- Exact reduction of the full multiple-weight input to a finite aperiodic
    singleton problem, with no hypothesis about the singleton inequality itself. -/
theorem finite_list_reduction [Finite E] (v : E → Fin r → K) (W : E → Set G)
    (hr : 0 < r) (hb : ∃ b, IsColumnBasis v b) (hfin : ∀ e, (W e).Finite)
    (hne : ∀ e, (W e).Nonempty) {p : ℕ} (hp : 0 < p) (ht : TameAfterQuotient p v W) :
    let v' := survivingColumns v W
    ∃ (B : Type) (_ : AddCommGroup B) (_ : Finite B) (_ : Finite (SurvivingCopies v W))
        (w : SurvivingCopies v W → B),
      (∃ b, IsColumnBasis v' b) ∧ Aperiodic (singleBasisSums v' w) ∧ NoNTorsion p B ∧
        (basisSums v W).ncard = Nat.card (periods (basisSums v W)) * (singleBasisSums v' w).ncard ∧
        fibreRankSum v' (singletonLists w) = fibreRankSum v (quotientLists v W) := by
  let Z := quotientLists v W
  let vc : Copy Z → Fin r → K := fun c => v c.1
  let wc : Copy Z → _ := fun c => c.2.val
  let w : SurvivingCopies v W → _ := fun c => wc c.val
  have hcopy : ∀ e, Finite (Z e) := fun e => (hfin e).image _
  have : Finite (Copy Z) := inferInstanceAs (Finite (Σ e, Z e))
  have hN : Finite (SurvivingCopies v W) := inferInstance
  have hS : singleBasisSums (survivingColumns v W) w = sumQuotient v W '' basisSums v W := by
    calc
      _ = singleBasisSums vc wc := singleBasisSums_nonloops vc wc
      _ = basisSums v Z := (basisSums_eq_singleBasisSums_copies v Z).symm
      _ = _ := basisSums_projectedLists v W _
  have hR : fibreRankSum (survivingColumns v W) (singletonLists w) = fibreRankSum v Z := by
    calc
      _ = fibreRankSum vc (singletonLists wc) := fibreRankSum_nonloops vc (singletonLists wc)
      _ = _ := fibreRankSum_copies v Z
  have hbase : ∃ b, IsColumnBasis (survivingColumns v W) b := by
    obtain ⟨b, hb⟩ := columnBasis_copies_exists (W := Z) hb (fun e => (hne e).image _)
    exact ⟨fun i => ⟨b i, hb.ne_zero_column i⟩, hb⟩
  have haper : Aperiodic (singleBasisSums (survivingColumns v W) w) := by
    rw [hS]
    exact aperiodic_image_periodQuotient _
  have ht' : NoNTorsion p (differenceGroup (range w)) := by
    rw [show range w = effectiveLabels v Z from range_nonloop_copy_label v Z]
    exact ht
  obtain ⟨b, hbc⟩ := hbase
  obtain ⟨B, hB, hBfin, w', ha, htB, hc, hf⟩ :=
    finite_single_reduction (survivingColumns v W) w (b ⟨0, hr⟩) ⟨b, hbc⟩ haper hp ht'
  refine ⟨B, hB, hBfin, hN, w', ⟨b, hbc⟩, ha, htB, ?_, hf.trans hR⟩
  rw [hc, hS]
  exact ncard_eq_card_periods_mul _

/-- Arithmetic transfer from the finite singleton bound, stated as a separate
    theorem so the application still needs to prove the finite case. -/
theorem basisWeightBound_of_reduced {B : Type*} [AddCommGroup B]
    (v : E → Fin r → K) (W : E → Set G) (w : SurvivingCopies v W → B)
    (hc : (basisSums v W).ncard = Nat.card (periods (basisSums v W)) *
      (singleBasisSums (survivingColumns v W) w).ncard)
    (hf : fibreRankSum (survivingColumns v W) (singletonLists w) = fibreRankSum v (quotientLists v W))
    (hbound : 1 + fibreRankSum (survivingColumns v W) (singletonLists w) ≤
      (singleBasisSums (survivingColumns v W) w).ncard + r) : BasisWeightBound v W := by
  dsimp only [BasisWeightBound]
  rw [hc, ← hf, ← Nat.mul_add]
  exact Nat.mul_le_mul_left _ hbound

end Journal.Weights

#print axioms Journal.Weights.basisWeightBound_rank_zero
#print axioms Journal.Weights.finite_list_reduction
#print axioms Journal.Weights.basisWeightBound_of_reduced
