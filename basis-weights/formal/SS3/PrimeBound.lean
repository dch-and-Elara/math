import SS3.Budget
import SS3.Cover
import SS3.Prime

open Set Journal.Weights
open scoped Matroid

namespace SS3

variable {E G : Type*} [Finite E] [AddCommGroup G] [Finite G]

/-- The local rank budget rules out bad models over cyclic prime-power groups. -/
theorem no_bad_prime_power_of_cyclic [IsAddCyclic G] {M : Matroid E} {W : E → Set G}
    (hb : Bad M W) {p k : ℕ} (hp : Nat.Prime p) (hc : Nat.card G = p ^ k) : False :=
  no_bad_cyclic_prime_power hb (fun _ hJ => hb.order_gt_one hJ) hp hc

-- Restrict to elements that can contribute a weight before invoking the
-- reduction, which takes lists that are nonempty on the whole ambient type.
theorem bound_of_no_bad_on_period_quotient (M : Matroid E) (W : E → Set G)
    (hr : rank M ≤ 3)
    (hexcl : ∀ (N : Matroid E) (V : E → Set (G ⧸ periods (sums M W))), Bad N V → False) :
    Bound M W := by
  classical
  let R : Set E := {e | (W e).Nonempty} ∩ M.E
  have hR : R ⊆ M.E := inter_subset_right
  have hbase_subset {B : Finset E} {f : E → G} (hB : M.IsBase (B : Set E))
      (hf : ∀ e ∈ B, f e ∈ W e) : (B : Set E) ⊆ R :=
    fun e he => ⟨⟨f e, hf e he⟩, hB.subset_ground he⟩
  by_cases hspan : M.Spanning R
  · let U : E → Set G := fun e => if e ∈ R then W e else {0}
    have hU {e : E} (he : e ∈ R) : U e = W e := ite_eq_left he
    have hv : Valid U := by
      intro e
      by_cases he : e ∈ R
      · rw [hU he]
        exact he.1
      · simp [U, he]
    have hrank : rank (M ↾ R) = rank M := congrArg ENat.toNat hspan.eRank_restrict
    have hs : sums (M ↾ R) U = sums M W := by
      ext s
      constructor
      · rintro ⟨B, hB, f, hf, rfl⟩
        have hBR := (Matroid.isBase_restrict_iff hR).mp hB
        refine ⟨B, hBR.isBase_of_spanning hspan, f, fun e he => ?_, rfl⟩
        simpa only [hU (hBR.subset he)] using hf e he
      · rintro ⟨B, hB, f, hf, rfl⟩
        have hBR := hbase_subset hB hf
        refine ⟨B, (hB.isBasis_of_subset hR hBR).isBase_restrict, f, fun e he => ?_, rfl⟩
        simpa only [hU (hBR he)] using hf e he
    have hbound : Bound (M ↾ R) U := by
      by_contra hf
      have hreject : ∀ V : E → Set (G ⧸ periods (sums (M ↾ R) U)),
          Bad (M ↾ R) V → False := by
        rw [hs]
        exact hexcl (M ↾ R)
      obtain ⟨V, hb⟩ := bad_of_failure hv (hrank.trans_le hr) hf
      exact hreject V hb
    let q := periodQuotient (sums M W)
    have hmass : mass (M ↾ R) (project q U) = mass M (project q W) := by
      unfold mass
      congr 1
      funext g
      have hfibre : fibre (project q U) g ∩ R = fibre (project q W) g ∩ M.E := by
        ext e
        constructor
        · rintro ⟨he, heR⟩
          change g ∈ q '' U e at he
          rw [hU heR] at he
          exact ⟨he, heR.2⟩
        · rintro ⟨he, heE⟩
          obtain ⟨w, hw, hq⟩ := he
          have heR : e ∈ R := ⟨⟨w, hw⟩, heE⟩
          refine ⟨?_, heR⟩
          change g ∈ q '' U e
          rw [hU heR]
          exact ⟨w, hw, hq⟩
      simp only [rk, M.restrict_eRk_eq', hfibre, M.eRk_inter_ground]
    unfold Bound at hbound ⊢
    dsimp only at hbound ⊢
    rw [hs, hrank, hmass] at hbound
    exact hbound
  · have hs : sums M W = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      rintro s ⟨B, hB, f, hf, _⟩
      exact hspan (hB.spanning_of_superset (hbase_subset hB hf) hR)
    have hlt : rk M R < rank M := by
      by_contra! h
      apply hspan
      apply (Matroid.spanning_iff_eRk_le hR).mpr
      have hfin := (M.eRank_ne_top_iff).mpr (inferInstance : M.RankFinite)
      calc
        M.eRank = (↑(rank M) : ℕ∞) := (ENat.natCast_toNat hfin).symm
        _ ≤ (↑(rk M R) : ℕ∞) := ENat.natCast_le_natCast.mpr h
        _ ≤ M.eRk R := ENat.natCast_toNat_le_self _
    have htop : periods (sums M W) = ⊤ := by
      rw [hs]
      ext x
      simp
    have hsub : Subsingleton (G ⧸ periods (sums M W)) := by
      rw [htop]
      exact QuotientAddGroup.subsingleton_quotient_top
    let q := periodQuotient (sums M W)
    have hmass : mass M (project q W) ≤ rk M R := by
      unfold mass
      rw [finsum_eq_single _ 0 (fun g hg => (hg (hsub.elim g 0)).elim)]
      have hfibre : fibre (project q W) 0 ∩ M.E ⊆ R := by
        rintro e ⟨he, heE⟩
        obtain ⟨w, hw, _⟩ := he
        exact ⟨⟨w, hw⟩, heE⟩
      unfold rk
      rw [← M.eRk_inter_ground (fibre (project q W) 0)]
      exact ENat.toNat_le_toNat (M.eRk_mono hfibre) (M.isRkFinite_set R).eRk_lt_top.ne
    have hProjected : sums M (project q W) = ∅ := by
      rw [sums_project]
      exact (congrArg (fun S : Set G => q '' S) hs).trans (image_empty _)
    apply bound_of_projected
    change 1 + mass M (project q W) ≤ (sums M (project q W)).ncard + rank M
    rw [hProjected, ncard_empty, zero_add]
    exact (Nat.add_le_add_left hmass 1).trans (show 1 + rk M R ≤ rank M by omega)

/-- The full period-corrected bound in ranks at most three over a finite
cyclic group of prime-power order. The weight sets may be empty. -/
theorem bound_cyclic_prime_power [IsAddCyclic G] (M : Matroid E) (W : E → Set G)
    (hr : rank M ≤ 3) {p k : ℕ} (hp : Nat.Prime p) (hc : Nat.card G = p ^ k) :
    Bound M W := by
  apply bound_of_no_bad_on_period_quotient M W hr
  let H := periods (sums M W)
  have hcyclic : IsAddCyclic (G ⧸ H) :=
    isAddCyclic_of_surjective (QuotientAddGroup.mk' H) (QuotientAddGroup.mk'_surjective H)
  have hdvd := H.card_quotient_dvd_card
  rw [hc] at hdvd
  obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow hp).mp hdvd
  intro N V hb
  exact no_bad_prime_power_of_cyclic hb hp hj

/-- The full bound also follows if, whenever the period quotient is
nontrivial, all its nontrivial subgroups share a nonzero element. -/
theorem bound_of_common_nonzero_in_period_quotient (M : Matroid E) (W : E → Set G)
    (hr : rank M ≤ 3)
    (hcommon : Nontrivial (G ⧸ periods (sums M W)) →
      ∃ x : G ⧸ periods (sums M W), x ≠ 0 ∧
        ∀ J : AddSubgroup (G ⧸ periods (sums M W)), J ≠ ⊥ → x ∈ J) : Bound M W := by
  apply bound_of_no_bad_on_period_quotient M W hr
  intro N V hb
  obtain ⟨J, hJ⟩ := exists_actual hb
  have hle := Nat.card_le_card_of_injective (Subtype.val : J → G ⧸ periods (sums M W))
    Subtype.val_injective
  have hne := Finite.one_lt_card_iff_nontrivial.mp ((hb.order_gt_one hJ).trans_le hle)
  obtain ⟨x, hx, hxJ⟩ := hcommon hne
  refine no_bad_of_common_actual_period hb ⟨x, hx, fun K hK => hxJ K ?_⟩
  intro hbot
  exact (Nat.ne_of_gt (hb.order_gt_one hK)) (K.eq_bot_iff_card.mp hbot)

end SS3
