import SS3.CoreContribution
import SS3.Inside
import SS3.MixedBase
import SS3.OnePartial
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Data.Set.Finite.Lemmas

/-! A small sumset obstruction using only local period groups. -/

open Set Journal.Weights

namespace SS3

variable {E G : Type*} [Finite E] [AddCommGroup G] [Finite G]
variable {M : Matroid E} {W : E → Set G}

omit [Finite G] in
private theorem localPair_join_core (hv : Valid W) (hs : Saturated M W) {a b : E}
    (ha : M.IsNonloop a) (hb : M.IsNonloop b) (hne : periods (W a) ≠ periods (W b)) :
    (core (periods (W a) ⊔ periods (W b)) (sums M W)).Nonempty := by
  obtain ⟨_, hi⟩ := ne_and_indep_pair_of_periods_ne hs ha hb hne
  obtain ⟨B, hB, hsub⟩ := hi.exists_isBase_superset
  let basis := (Set.toFinite B).toFinset
  have hcoe : (basis : Set E) = B := Set.Finite.coe_toFinset _
  let f (e : E) := (hv e).choose
  refine ⟨∑ e ∈ basis, f e, base_period_core (hcoe.symm ▸ hB) ?_ ?_ ?_⟩
  · exact fun e _ => (hv e).choose_spec
  · exact (show a ∈ (basis : Set E) from hcoe.symm ▸ hsub (mem_insert a _))
  · exact (show b ∈ (basis : Set E) from hcoe.symm ▸ hsub (mem_insert_of_mem a (mem_singleton b)))

/-- Two disjoint cosets in the sumset, with orders controlled by a least local period group. -/
theorem local_coset_witness (hv : Valid W) (hs : Saturated M W)
    (ha : Aperiodic (sums M W)) (hr : 0 < rank M)
    (hJ : ∀ e, M.IsNonloop e → 1 < Nat.card (periods (W e))) :
    ∃ (X J R : AddSubgroup G) (g y : G),
      1 < Nat.card X ∧ ¬ X ≤ J ∧ ¬ J ≤ X ∧ Nat.card X ≤ Nat.card R ∧ R ≤ X ⊔ J ∧
        orbit (X ⊔ J) g ⊆ sums M W ∧ orbit R y ⊆ sums M W ∧
        Disjoint (orbit (X ⊔ J) g) (orbit R y) := by
  classical
  let S := sums M W
  have : M.RankPos := (Matroid.rankPos_iff M).2 fun hB => by
    simp [rank, ← hB.encard_eq_eRank] at hr
  let nonloops : Set E := {e | M.IsNonloop e}
  obtain ⟨a, haN, hmin⟩ := Set.exists_min_image nonloops (fun e => Nat.card (periods (W e)))
    (Set.toFinite nonloops) M.exists_isNonloop
  let X := periods (W a)
  have haX : 1 < Nat.card X := hJ a haN
  obtain ⟨b, hbN, hXJ⟩ : ∃ b, M.IsNonloop b ∧ ¬ X ≤ periods (W b) := by
    by_contra! hall
    have hzero (x : X) : (x : G) = 0 :=
      common_period_eq_zero M W hr ha x fun e he => hall e he x.property
    have : Subsingleton X := ⟨fun x y => Subtype.ext ((hzero x).trans (hzero y).symm)⟩
    exact (ne_of_gt haX) (Nat.card_of_subsingleton (0 : X))
  let J := periods (W b)
  have hJX : ¬ J ≤ X := fun hle =>
    hXJ (AddSubgroup.eq_of_le_of_card_ge hle (hmin b hbN)).ge
  let K := X ⊔ J
  have hXK : X ≤ K := le_sup_left
  obtain ⟨g, hg⟩ := localPair_join_core hv hs haN hbN (fun h => hXJ h.le)
  have hmain : orbit K g ⊆ S := mem_core_iff_orbit_subset.mp hg
  have hpositive := partialMass_pos S K ha (haX.trans_le (AddSubgroup.card_le_of_le hXK))
  obtain ⟨z, hz, hzpartial⟩ := (Set.ncard_pos (Set.toFinite (S \ core K S))).mp hpositive
  have hzout : z ∉ orbit K g := by
    intro hzmem
    apply hzpartial
    apply mem_core_iff_orbit_subset.mpr
    rwa [orbit_eq_of_mem hzmem]
  obtain ⟨B, hB, f, hf, hsum⟩ := hz
  obtain ⟨d, hd⟩ := hB.nonempty
  have hdN := hB.indep.isNonloop_of_mem hd
  let D := periods (W d)
  obtain ⟨R, y, hXR, hRK, hsecond, hyout⟩ : ∃ (R : AddSubgroup G) (y : G),
      Nat.card X ≤ Nat.card R ∧ R ≤ K ∧ orbit R y ⊆ S ∧ y ∉ orbit K g := by
    by_cases hDK : D ≤ K
    · have hzcore : z ∈ core D S := by
        rw [← hsum, ← sup_idem D]
        exact base_period_core hB hf hd hd
      exact ⟨D, z, hmin d hdN, hDK, mem_core_iff_orbit_subset.mp hzcore, hzout⟩
    · have hne : periods (W d) ≠ periods (W a) := by
        intro h
        apply hDK
        change periods (W d) ≤ K
        rw [h]
        exact hXK
      let T := D ⊔ X
      obtain ⟨w, hw⟩ := localPair_join_core hv hs hdN haN hne
      have hwhole : orbit T w ⊆ S := mem_core_iff_orbit_subset.mp hw
      -- The second complete coset meets the complement of the first one in full X-cosets.
      obtain ⟨y, hyT, hyout⟩ : ∃ y ∈ orbit T w, y ∉ orbit K g := by
        by_contra! hall
        have hwK : w ∈ orbit K g := hall w (mem_orbit_self T w)
        apply hDK
        intro d' hd'
        have hwd : w + d' ∈ orbit T w := by
          simpa only [mem_orbit, add_sub_cancel_left] using ((le_sup_left : D ≤ T) hd')
        have hw' := hall (w + d') hwd
        rwa [← orbit_eq_of_mem hwK, mem_orbit, add_sub_cancel_left] at hw'
      refine ⟨X, y, le_rfl, hXK, fun y' hy' => hwhole ?_, hyout⟩
      rw [← orbit_eq_of_mem hyT]
      exact mem_orbit.mpr ((le_sup_right : X ≤ T) (mem_orbit.mp hy'))
  refine ⟨X, J, R, g, y, haX, hXJ, hJX, hXR, hRK, hmain, hsecond, ?_⟩
  refine disjoint_left.mpr fun t htK htR => hyout ?_
  have ht : t ∈ orbit K y := mem_orbit.mpr (hRK (mem_orbit.mp htR))
  have heq := (orbit_eq_of_mem ht).symm.trans (orbit_eq_of_mem htK)
  exact heq ▸ mem_orbit_self K y

/-- Positive rank and nontrivial local periods force at least six sums in an aperiodic instance. -/
theorem small_image_obstruction (hv : Valid W) (hs : Saturated M W)
    (ha : Aperiodic (sums M W)) (hr : 0 < rank M)
    (hJ : ∀ e, M.IsNonloop e → 1 < Nat.card (periods (W e))) : 6 ≤ (sums M W).ncard := by
  obtain ⟨X, J, R, g, y, hX, _, hJX, hXR, _, hmain, hsecond, hdisj⟩ :=
    local_coset_witness hv hs ha hr hJ
  let K := X ⊔ J
  have hXK : X < K := lt_of_le_not_ge le_sup_left (fun hle => hJX (le_sup_right.trans hle))
  have hK4 : 4 ≤ Nat.card K := by
    obtain ⟨m, hm⟩ := AddSubgroup.card_dvd_of_le hXK.le
    have hlt := AddSubgroup.card_lt_of_lt hXK
    have hm2 : 2 ≤ m := by
      by_contra! hmlt
      have hle := Nat.mul_le_mul_left (Nat.card X) (show m ≤ 1 by omega)
      rw [← hm, Nat.mul_one] at hle
      omega
    rw [hm]
    exact Nat.mul_le_mul hX hm2
  have hcount := ncard_le_ncard (union_subset hmain hsecond)
  rw [ncard_union_eq hdisj, ncard_orbit, ncard_orbit] at hcount
  exact (Nat.add_le_add hK4 (hX.trans_le hXR)).trans hcount

end SS3
