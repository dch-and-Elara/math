import SS3.Defs
import Weights.Theorems

/-! Kneser's inequality from the represented list-weight bound in rank two. -/

open Set Journal.Weights
open scoped BigOperators Pointwise

namespace SS3

variable {G : Type*} [AddCommGroup G]

private noncomputable def kneserColumns : Fin 2 → Fin 2 → ℚ := Pi.basisFun ℚ (Fin 2)

private def kneserLists (A B : Set G) : Fin 2 → Set G := ![A, B]

private theorem kneserColumns_basis : IsColumnBasis kneserColumns id := by
  have h : basisMatrix kneserColumns id = 1 := by
    ext i j
    simp [basisMatrix, kneserColumns, Pi.basisFun_apply, Pi.single_apply, Matrix.one_apply]
  simp [IsColumnBasis, h]

private theorem kneser_basisSums (A B : Set G) :
    basisSums kneserColumns (kneserLists A B) = A + B := by
  ext g
  constructor
  · rintro ⟨b, hb, labels, hlabels, hsum⟩
    let p := Equiv.ofBijective b ⟨hb.injective, Finite.surjective_of_injective hb.injective⟩
    have hlist (i : Fin 2) : labels (p.symm i) ∈ kneserLists A B i := by
      have hpreimage : b (p.symm i) = i := p.apply_symm_apply i
      simpa only [hpreimage] using hlabels (p.symm i)
    refine ⟨labels (p.symm 0), by simpa [kneserLists] using hlist 0,
      labels (p.symm 1), by simpa [kneserLists] using hlist 1, ?_⟩
    calc
      labels (p.symm 0) + labels (p.symm 1) = ∑ i, labels (p.symm i) :=
        (Fin.sum_univ_two (fun i => labels (p.symm i))).symm
      _ = ∑ i, labels i := p.symm.sum_comp labels
      _ = g := hsum
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨id, kneserColumns_basis, ![a, b],
      by simp [Fin.forall_fin_two, kneserLists, ha, hb],
      by simp [Fin.sum_univ_two]⟩

omit [AddCommGroup G] in
private theorem kneser_fibreRankSum [Finite G] (A B : Set G) :
    fibreRankSum kneserColumns (kneserLists A B) = A.ncard + B.ncard := by
  classical
  let : Fintype G := Fintype.ofFinite G
  have hrank (g : G) : fibreRank kneserColumns (kneserLists A B) g =
      ∑ i : Fin 2, if g ∈ kneserLists A B i then 1 else 0 := by
    let indices := Finset.univ.filter fun i : Fin 2 => g ∈ kneserLists A B i
    have hrange : range (kneserColumns ∘ (Subtype.val : indices → Fin 2)) =
        kneserColumns '' {i | g ∈ kneserLists A B i} := by
      rw [Set.range_comp]
      congr 1
      ext i
      simp [indices]
    have hlin : LinearIndependent ℚ (kneserColumns ∘ (Subtype.val : indices → Fin 2)) :=
      (Pi.basisFun ℚ (Fin 2)).linearIndependent.comp _ Subtype.val_injective
    rw [fibreRank, ← hrange, finrank_span_eq_card hlin, Fintype.card_coe, Finset.sum_boole]
    rfl
  have hsum (T : Set G) : (∑ g : G, if g ∈ T then 1 else 0) = T.ncard := by
    have hfilter : Finset.univ.filter (· ∈ T) = (Set.toFinite T).toFinset := by
      ext g
      simp
    rw [Finset.sum_boole, hfilter, Set.ncard_eq_toFinset_card T (Set.toFinite T)]
    rfl
  rw [fibreRankSum, finsum_eq_sum_of_fintype]
  simp_rw [hrank, Fin.sum_univ_two, Finset.sum_add_distrib, hsum]
  rfl

/-- The aperiodic form of Kneser's inequality for two nonempty subsets. -/
theorem kneser_aperiodic [Finite G] (A B : Set G) (hA : A.Nonempty) (hB : B.Nonempty)
    (ha : Aperiodic (A + B)) : A.ncard + B.ncard ≤ (A + B).ncard + 1 := by
  let W := kneserLists A B
  have hne : ∀ i, (W i).Nonempty := by
    simp [W, kneserLists, Fin.forall_fin_two, hA, hB]
  have : ∀ i, Finite (W i) := fun i => Set.toFinite (W i)
  have : Finite (Copy W) := inferInstanceAs (Finite (Σ i, W i))
  have hc : (Nat.card G : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hb := columnBasis_copies_exists ⟨id, kneserColumns_basis⟩ hne
  have hs : singleBasisSums (fun c : Copy W => kneserColumns c.1) (fun c => c.2.val) =
      A + B := (basisSums_eq_singleBasisSums_copies kneserColumns W).symm.trans
        (kneser_basisSums A B)
  have h := finite_single_aperiodic_bound (fun c : Copy W => kneserColumns c.1)
    (fun c => c.2.val) hb (hs.symm ▸ ha) hc
  rw [fibreRankSum_copies, kneser_fibreRankSum A B, hs] at h
  omega

/-- Kneser's inequality on the quotient by the full period group of the sumset. -/
theorem kneser_projected [Finite G] (A B : Set G) (hA : A.Nonempty) (hB : B.Nonempty) :
    let q := periodQuotient (A + B)
    (q '' A).ncard + (q '' B).ncard ≤ (q '' (A + B)).ncard + 1 := by
  let q := periodQuotient (A + B)
  change (q '' A).ncard + (q '' B).ncard ≤ (q '' (A + B)).ncard + 1
  have hs : q '' (A + B) = q '' A + q '' B := Set.image_add q
  rw [hs]
  exact kneser_aperiodic (q '' A) (q '' B) (hA.image q) (hB.image q)
    (hs ▸ aperiodic_image_periodQuotient (A + B))

end SS3
