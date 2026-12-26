import SS3.Theorem
import Mathlib.Combinatorics.Matroid.Dual

open Set Journal.Weights

namespace SS3

variable {E G : Type*} [AddCommGroup G]

private theorem periods_image_sub (S : Set G) (a : G) :
    periods ((fun x => a - x) '' S) = periods S := by
  have hmem (x : G) : x ∈ (fun y => a - y) '' S ↔ a - x ∈ S := by
    constructor
    · rintro ⟨y, hy, rfl⟩
      simpa only [sub_sub_cancel] using hy
    · intro hx
      exact ⟨a - x, hx, sub_sub_cancel a x⟩
  ext t
  simp only [mem_periods, hmem, sub_add_eq_sub_sub]
  constructor
  · intro h x
    simpa only [sub_sub_cancel, add_sub_cancel_right] using (h (a - (x + t))).symm
  · intro h x
    simpa only [sub_add_cancel] using (h (a - x - t)).symm

variable [Finite E]

/-- A dual basis sum is the ground-set weight sum minus a primal basis sum. -/
theorem basisSums_dual_eq_image (M : Matroid E) (w : E → G) :
    basisSums M✶ w =
      (fun x => (∑ e ∈ (Set.toFinite M.E).toFinset, w e) - x) '' basisSums M w := by
  classical
  let ground := (Set.toFinite M.E).toFinset
  change basisSums M✶ w = (fun x => (∑ e ∈ ground, w e) - x) '' basisSums M w
  have hground : (ground : Set E) = M.E := Set.Finite.coe_toFinset _
  have hcompl (B : Finset E) : ((ground \ B : Finset E) : Set E) = M.E \ (B : Set E) := by
    rw [Finset.coe_sdiff, hground]
  have hweight (B : Finset E) (hB : (B : Set E) ⊆ M.E) :
      (∑ e ∈ ground \ B, w e) = (∑ e ∈ ground, w e) - ∑ e ∈ B, w e := by
    have hsub : B ⊆ ground := by
      intro e he
      change e ∈ (ground : Set E)
      rw [hground]
      exact hB he
    apply eq_sub_of_add_eq
    exact Finset.sum_sdiff hsub
  ext s
  constructor
  · rintro ⟨B, hB, rfl⟩
    have hB_ground : (B : Set E) ⊆ M.E := by
      simpa only [Matroid.dual_ground] using hB.subset_ground
    refine ⟨∑ e ∈ ground \ B, w e, ⟨ground \ B, ?_, rfl⟩, ?_⟩
    · rw [hcompl]
      exact hB.compl_isBase_of_dual
    · change (∑ e ∈ ground, w e) - (∑ e ∈ ground \ B, w e) = ∑ e ∈ B, w e
      rw [hweight B hB_ground, sub_sub_cancel]
  · rintro ⟨_, ⟨B, hB, rfl⟩, rfl⟩
    refine ⟨ground \ B, ?_, hweight B hB.subset_ground⟩
    rw [hcompl]
    exact hB.compl_isBase_dual

theorem basisSums_dual_card (M : Matroid E) (w : E → G) :
    (basisSums M✶ w).ncard = (basisSums M w).ncard := by
  let a := ∑ e ∈ (Set.toFinite M.E).toFinset, w e
  have hinv : Function.Involutive (fun x => a - x) := fun x => sub_sub_cancel a x
  rw [basisSums_dual_eq_image]
  exact Set.ncard_image_of_injective _ hinv.injective

theorem basisSums_dual_periods (M : Matroid E) (w : E → G) :
    periods (basisSums M✶ w) = periods (basisSums M w) := by
  rw [basisSums_dual_eq_image]
  exact periods_image_sub _ _

omit [AddCommGroup G] in
/-- Each ground element contributes to just one weight fibre. -/
theorem singleton_mass_le (M : Matroid E) (w : E → G) :
    mass M (fun e => {w e}) ≤ M.E.ncard := by
  classical
  let ground := (Set.toFinite M.E).toFinset
  have hfibre (g : G) : fibre (fun e => {w e}) g ∩ M.E =
      ((ground.filter fun e => w e = g) : Set E) := by
    ext e
    simp [fibre, ground, eq_comm, and_comm]
  have hrank (g : G) :
      rk M (fibre (fun e => {w e}) g) ≤ (ground.filter fun e => w e = g).card := by
    rw [rk, ← M.eRk_inter_ground, hfibre]
    exact ENat.toNat_le_of_le_natCast (by
      simpa only [Set.encard_coe_eq_coe_finsetCard] using
        M.eRk_le_encard (ground.filter fun e => w e = g))
  have hsupport : Function.support (fun g => rk M (fibre (fun e => {w e}) g)) ⊆
      (ground.image w : Set G) := by
    intro g hg
    obtain ⟨e, he⟩ := Finset.card_pos.mp ((Nat.pos_of_ne_zero hg).trans_le (hrank g))
    obtain ⟨heG, hew⟩ := Finset.mem_filter.mp he
    exact Finset.mem_image.mpr ⟨e, heG, hew⟩
  rw [mass, finsum_eq_sum_of_support_subset _ hsupport]
  calc
    _ ≤ ∑ g ∈ ground.image w, (ground.filter fun e => w e = g).card :=
      Finset.sum_le_sum fun g _ => hrank g
    _ = ground.card :=
      (Finset.card_eq_sum_card_fiberwise fun e he => Finset.mem_image_of_mem w he).symm
    _ = M.E.ncard := (Set.ncard_eq_toFinset_card _ _).symm

end SS3
