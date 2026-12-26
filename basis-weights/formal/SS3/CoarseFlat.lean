import SS3.Budget
import SS3.Ceiling

open Set Journal.Weights
open scoped Classical Pointwise

namespace SS3

variable {E G : Type*} [AddCommGroup G]

private theorem mem_periods_add_right {A B : Set G} {t : G} (ht : t ∈ periods A) :
    t ∈ periods (A + B) := by
  have hshift {d : G} (hd : d ∈ periods A) {g : G} (hg : g ∈ A + B) :
      g + d ∈ A + B := by
    obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_add.mp hg
    rw [add_right_comm a b d]
    exact Set.add_mem_add ((mem_periods.mp hd a).mpr ha) hb
  refine mem_periods.mpr fun g => ⟨fun hg => ?_, hshift ht⟩
  simpa only [add_assoc, add_neg_cancel, add_zero] using hshift ((periods A).neg_mem ht) hg

variable [Finite E]

/-- Two fine fibres of joint rank at least two in a coarse fibre with ceiling
at most one have joint rank two and span the contracted element. -/
theorem low_ceiling_forces_closure_and_rank_two (M : Matroid E) (W : E → Set G)
    (e : E) (he : M.IsNonloop e) (x y : G) (hp : y - x ∈ periods (W e))
    (hr : 2 ≤ rk M (fibre W x ∪ fibre W y)) (hlow : ceilingProfile M W e x ≤ 1) :
    e ∈ M.closure (fibre W x ∪ fibre W y) ∧ rk M (fibre W x ∪ fibre W y) = 2 := by
  let q := periodQuotient (through M W e)
  let A := fibre W x ∪ fibre W y
  let Y := fibre (project q W) (q x)
  have hp' : y - x ∈ periods (through M W e) := mem_periods_add_right hp
  have hq : q x = q y :=
    (QuotientAddGroup.mk'_eq_mk' _).mpr ⟨y - x, hp', by rw [add_comm x, sub_add_cancel]⟩
  have hsub : A ⊆ Y := by
    rintro a (hx | hy)
    · exact ⟨x, hx, rfl⟩
    · exact ⟨y, hy, hq.symm⟩
  have hmono := rk_mono M hsub
  have hY_lower : 2 ≤ rk M Y := hr.trans hmono
  have hcoarse : rk M Y = ceilingProfile M W e x +
      (if e ∈ M.closure Y ∧ q x ∉ q '' W e then 1 else 0) :=
    coarse_rank_eq_ceiling_add M W e he q (q x)
  have hspan : e ∈ M.closure Y ∧ q x ∉ q '' W e := by
    by_contra h
    rw [ite_eq_right h, Nat.add_zero] at hcoarse
    omega
  rw [ite_eq_left hspan] at hcoarse
  have hY : rk M Y = 2 := by
    have hupper : rk M Y ≤ 2 := hcoarse.trans_le (Nat.add_le_add_right hlow 1)
    exact hupper.antisymm hY_lower
  have hA : rk M A = 2 := (hmono.trans hY.le).antisymm hr
  have hrank : M.eRk Y ≤ M.eRk A := by
    rw [← ENat.natCast_toNat (M.isRkFinite_set Y).eRk_lt_top.ne,
      ← ENat.natCast_toNat (M.isRkFinite_set A).eRk_lt_top.ne]
    exact ENat.natCast_le_natCast.mpr (hY.trans hA.symm).le
  have hclosure := (M.isRkFinite_set A).closure_eq_closure_of_subset_of_eRk_ge_eRk hsub hrank
  exact ⟨hclosure.symm ▸ hspan.1, hA⟩

theorem low_ceiling_forces_closure (M : Matroid E) (W : E → Set G)
    (e : E) (he : M.IsNonloop e) (x y : G) (hp : y - x ∈ periods (W e))
    (hr : 2 ≤ rk M (fibre W x ∪ fibre W y)) (hlow : ceilingProfile M W e x ≤ 1) :
    e ∈ M.closure (fibre W x ∪ fibre W y) :=
  (low_ceiling_forces_closure_and_rank_two M W e he x y hp hr hlow).1

/-- In a saturated weighting the loss of a nonloop from the second fibre
forces an additional rank when that fibre already has positive rank. -/
theorem two_le_rk_fibre_union_of_mem_not_mem (M : Matroid E) (W : E → Set G)
    (hs : Saturated M W) (a : E) (ha : M.IsNonloop a) (x y : G)
    (hx : x ∈ W a) (hy : y ∉ W a) (hyr : 1 ≤ profile M W y) :
    2 ≤ rk M (fibre W x ∪ fibre W y) := by
  have hn : a ∉ M.closure (fibre W y) :=
    fun h => hy ((saturated_closure M W hs a ha.mem_ground y).mp h)
  have hsub : insert a (fibre W y) ⊆ fibre W x ∪ fibre W y :=
    insert_subset (Or.inl hx) subset_union_right
  have hmono := rk_mono M hsub
  rw [rk_insert_step M a ha.mem_ground, ite_eq_right hn] at hmono
  exact (Nat.add_le_add_right hyr 1).trans hmono

end SS3
