import SS3.Rows
import SS3.TypeThree
import SS3.CoarseFlat
import SS3.PureDip

/-! In a pure row a change of a nonloop cannot occur at constant rank one.
An independent basis of a different type would lie in a rank-two flat. -/
namespace SS3
open Set Journal.Weights
variable {G E : Type*} [AddCommGroup G] [Finite G] [Finite E] {M : Matroid E} {W : E → Set G}
variable {P Q L : AddSubgroup G} {x y : G} {a : E}

theorem Pure.two_of_variation (h : Pure M W L P x)
    (hb : Bad M W) (hl : LeastLow M W L) (hp : Realized M W L P)
    (hd : ¬ ∃ t, Dip M W L P t) (ha : M.IsNonloop a)
    (hx : x ∈ W a) (hy : y ∈ orbit L x) (hmiss : y ∉ W a) :
    ∀ t ∈ orbit L x, 2 ≤ profile M W t := by
  have hc := high_on_pure hb hl hp h hd
  intro t ht
  rw [hc t ht]
  by_contra! hlt
  have hpos : 1 ≤ profile M W x := by
    have hsub : ({a} : Set E) ⊆ fibre W x := singleton_subset_iff.mpr hx
    have hi := ENat.toNat_le_toNat (ha.indep.encard_le_eRk_of_subset hsub)
      (M.isRkFinite_set _).eRk_lt_top.ne
    simpa only [encard_singleton,ENat.toNat_one,profile,rk] using hi
  have hyr : 1 ≤ profile M W y := by rwa [hc y hy, ← hc x (mem_orbit_self L x)]
  have hr := two_le_rk_fibre_union_of_mem_not_mem M W hb.sat a ha x y hx hmiss hyr
  obtain ⟨Q,hq,hne⟩ := hl.exists_realized_ne hb hp
  obtain ⟨J,⟨e,he,rfl⟩,hne',hle⟩ := hq.2
  obtain ⟨B,hB,heB,hAll⟩ := type_basis hb hl hq.1 he hle hne'
  have hforce (i : E) (hi : i ∈ B) :
      i ∈ M.closure (fibre W x ∪ fibre W y) ∧ rk M (fibre W x ∪ fibre W y) = 2 := by
    obtain ⟨hiQ,hiL⟩ := hAll i hi
    have hi' := hB.indep.isNonloop_of_mem hi
    have hsum := hp.1.sup_eq hq.1 hb hl hne
    have hdiff : y - x ∈ P ⊔ Q := hsum.symm ▸ mem_orbit.mp hy
    obtain ⟨p,hp',q,hq',heq⟩ := AddSubgroup.mem_sup.mp hdiff
    have hyq : x+q = y + -p := by
      rw [← sub_eq_add_neg,eq_sub_iff_add_eq,add_assoc,add_comm q p,heq,add_comm,sub_add_cancel]
    have heqy : fibre W (x+q) = fibre W y := by
      rw [hyq]
      exact h.fibre_eq hb.sat (hp.1.le_low hb hl.1) hy (P.neg_mem hp')
    have hj : x+q-x ∈ periods (W i) := by
      rw [add_sub_cancel_left]
      exact hiQ hq'
    have hu : ceilingProfile M W i x ≤ 1 := (hl.ceiling_le hb hi' hiL x).trans (by omega)
    have hm := low_ceiling_forces_closure_and_rank_two M W i hi' x (x+q) hj (by rwa [heqy]) hu
    rwa [heqy] at hm
  have hsub : (B : Set E) ⊆ M.closure (fibre W x ∪ fibre W y) := fun i hi => (hforce i hi).1
  have hmono := rk_mono M hsub
  rw [rk, rk, hB.eRk_eq_eRank, M.eRk_closure_eq, ← rank,hb.rank_eq,← rk,(hforce e heB).2] at hmono
  omega

end SS3
