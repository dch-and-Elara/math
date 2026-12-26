import Extension.TrimMinor
import Apps.Ambient
import Mathlib.Combinatorics.Matroid.Map

open Set Matroid Journal.Weights

namespace SS3

variable {E G : Type*} [AddCommGroup G]

private theorem rank_three_singleton_fine [Finite E] (M : Matroid E) (w : E → G)
    (hr : rank M ≤ 3) (ha : Aperiodic (basisSums M w)) :
    1 + mass M (fun e => {w e}) ≤ (basisSums M w).ncard + rank M := by
  rw [← sums_singletons] at ha ⊢
  exact fine_of_aperiodic_bound ha
    (rank_three_abelian M _ (fun e => singleton_nonempty (w e))
      (fun e => finite_singleton (w e)) hr)

private theorem bound_of_dual_excess_le_three [Finite E] (M : Matroid E) (w : E → G)
    (ha : Aperiodic (basisSums M w))
    (h : mass M✶ (fun e => {w e}) - rank M✶ ≤ 3) :
    1 + (mass M (fun e => {w e}) - rank M) ≤ (basisSums M w).ncard := by
  let P := colourTrimMinor M w
  have hP := colourTrimMinor_rank_corank M w
  have hp : rank P ≤ 3 := hP.1.le.trans h
  have haP : Aperiodic (basisSums P w) := by
    simpa only [P, Aperiodic, basisSums_colourTrimMinor_periods] using ha
  have hb := rank_three_singleton_fine P w hp haP
  change 1 + mass (colourTrimMinor M w) (fun e => {w e}) ≤
    (basisSums (colourTrimMinor M w) w).ncard + rank (colourTrimMinor M w) at hb
  rw [(colourTrimMinor_masses M w).1, colourTrimMinor_ncard, hP.1,
    basisSums_colourTrimMinor_card] at hb
  omega

private theorem bound_of_min_excess_le_three [Finite E] (M : Matroid E) (w : E → G)
    (ha : Aperiodic (basisSums M w))
    (h : min (mass M (fun e => {w e}) - rank M)
      (mass M✶ (fun e => {w e}) - rank M✶) ≤ 3) :
    1 + max (mass M (fun e => {w e}) - rank M)
      (mass M✶ (fun e => {w e}) - rank M✶) ≤ (basisSums M w).ncard := by
  rcases le_total (mass M (fun e => {w e}) - rank M)
      (mass M✶ (fun e => {w e}) - rank M✶) with hUV | hVU
  · rw [max_eq_right hUV]
    have haD : Aperiodic (basisSums M✶ w) := by
      simpa only [Aperiodic, basisSums_dual_periods] using ha
    rw [min_eq_left hUV] at h
    rw [← basisSums_dual_card M w]
    exact bound_of_dual_excess_le_three M✶ w haD (by simpa only [Matroid.dual_dual] using h)
  · rw [max_eq_left hVU]
    rw [min_eq_right hVU] at h
    exact bound_of_dual_excess_le_three M w ha h

private theorem eRk_ground_subtype (M : Matroid E) (X : Set E) :
    (M.restrictSubtype M.E).eRk (Subtype.val ⁻¹' X) = M.eRk X := by
  obtain ⟨I, hI⟩ := (M.restrictSubtype M.E).exists_isBasis (Subtype.val ⁻¹' X) (by simp)
  have h := Matroid.restrictSubtype_ground_isBasis_iff.mp hI
  change M.IsBasis (Subtype.val '' I) (Subtype.val '' (Subtype.val ⁻¹' X)) at h
  rw [Set.image_preimage_eq_inter_range, Subtype.range_coe] at h
  rw [hI.eRk_eq_encard, ← M.eRk_inter_ground X, h.eRk_eq_encard,
    Subtype.val_injective.encard_image]

private theorem rank_ground_subtype (M : Matroid E) :
    rank (M.restrictSubtype M.E) = rank M := by
  have h := eRk_ground_subtype M univ
  simpa only [rank, preimage_univ, Matroid.eRk_univ_eq] using congrArg ENat.toNat h

omit [AddCommGroup G] in
private theorem mass_ground_subtype (M : Matroid E) (w : E → G) :
    mass (M.restrictSubtype M.E) (fun e => {w e}) = mass M (fun e => {w e}) := by
  apply finsum_congr
  intro g
  exact congrArg ENat.toNat (eRk_ground_subtype M (fibre (fun e => {w e}) g))

private theorem basisSums_ground_subtype (M : Matroid E) (w : E → G) :
    basisSums (M.restrictSubtype M.E) (fun e => w e) = basisSums M w := by
  classical
  let v := Function.Embedding.subtype (· ∈ M.E)
  ext s
  constructor
  · rintro ⟨B, hB, rfl⟩
    refine ⟨B.map v, ?_, by rw [Finset.sum_map]; rfl⟩
    rw [Finset.coe_map]
    exact Matroid.restrictSubtype_ground_isBase_iff.mp hB
  · rintro ⟨B, hB, rfl⟩
    let B' := B.subtype (· ∈ M.E)
    have he : B'.map v = B := Finset.subtype_map_of_mem (fun _ hx => hB.subset_ground hx)
    refine ⟨B', Matroid.restrictSubtype_ground_isBase_iff.mpr ?_, ?_⟩
    · change M.IsBase (v '' (B' : Set M.E))
      rwa [← Finset.coe_map, he]
    · rw [← he, Finset.sum_map]
      rfl

/-- The two-sided singleton bound under the small-excess condition.
Only the ground set needs to be finite, and the label group is arbitrary. -/
theorem singleton_bound_of_min_excess_le_three (M : Matroid E) [M.Finite] (w : E → G)
    (ha : Aperiodic (basisSums M w)) :
    let U := mass M (fun e => {w e}) - rank M
    let V := mass M✶ (fun e => {w e}) - rank M✶
    min U V ≤ 3 → 1 + max U V ≤ (basisSums M w).ncard := by
  let : Finite M.E := M.ground_finite.to_subtype
  have h := bound_of_min_excess_le_three (M.restrictSubtype M.E) (fun e => w e)
  have hdRank : rank (M✶.restrictSubtype M.E) = rank M✶ := rank_ground_subtype M✶
  have hdMass : mass (M✶.restrictSubtype M.E) (fun e => {w e}) =
      mass M✶ (fun e => {w e}) := mass_ground_subtype M✶ w
  rw [basisSums_ground_subtype, Matroid.restrictSubtype_dual, rank_ground_subtype M,
    mass_ground_subtype M w, hdRank, hdMass] at h
  exact h ha

end SS3
