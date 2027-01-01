import Wild.AllFields
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.Coset.Card


noncomputable section
open Module Journal.Weights
namespace Wild
variable {G : Type*} [AddCommGroup G] [Finite G] {p r : ℕ} [Fact p.Prime]
set_option maxHeartbeats 900000

abbrev Points (p r : ℕ) := Fin r → ZMod p
def pointLists (w : Points p r ≃ G) := singletonLists w
def points (p r : ℕ) : Points p r → Fin r → ZMod p := fun x => x

theorem pointBasis : ∃ b, IsColumnBasis (points p r) b := by
  let b := fun j : Fin r => (1 : Matrix (Fin r) (Fin r) (ZMod p)).col j
  refine ⟨b,?_⟩
  change (1 : Matrix (Fin r) (Fin r) (ZMod p)).det ≠ 0
  simp

omit [Finite G] in
theorem countCoset (w : Points p r ≃ G) (H : AddSubgroup G) (g : G ⧸ H)
    (h : ℕ) (hh : Nat.card H = p ^ h) :
    let W := projectedLists (QuotientAddGroup.mk' H) (pointLists w)
    h ≤ fibreRank (points p r) W g ∧
      (g ≠ QuotientAddGroup.mk' H (w 0) → h < fibreRank (points p r) W g) := by
  classical
  intro W
  let q := QuotientAddGroup.mk' H
  let U := Submodule.span (ZMod p) (points p r '' {x | g ∈ W x})
  obtain ⟨a,ha⟩ := QuotientAddGroup.mk'_surjective H g
  have eq (t : H) : q (a + t.val) = g := by
    rw [map_add, show q a = g from ha,
      show q t.val = 0 from (QuotientAddGroup.eq_zero_iff _).mpr t.property,add_zero]
  let f (t : H) : U := ⟨w.symm (a+t.val),Submodule.subset_span
    ⟨w.symm (a+t.val),⟨_,rfl,by rw [w.apply_symm_apply]; exact eq t⟩,rfl⟩⟩
  have hf : Function.Injective f := by
    intro t s he
    exact Subtype.ext (add_left_cancel (w.symm.injective (congrArg Subtype.val he)))
  have hc : Nat.card U = p ^ finrank (ZMod p) U := by
    let := Fintype.ofFinite U
    rw [Nat.card_eq_fintype_card,Module.card_eq_pow_finrank (K := ZMod p),ZMod.card]
  have hle := Nat.card_le_card_of_injective f hf
  rw [hh,hc] at hle
  have hp := (Fact.out : p.Prime).one_lt
  have hr := (Nat.pow_le_pow_iff_right hp).mp hle
  refine ⟨hr,fun hn => lt_of_le_of_ne hr ?_⟩
  intro he
  change h = finrank (ZMod p) U at he
  have hsur := ((Nat.bijective_iff_injective_and_card f).mpr ⟨hf,by rw [hh,hc,he]⟩).2
  obtain ⟨t,ht⟩ := hsur 0
  have e : w.symm (a + t.val) = 0 := congrArg Subtype.val ht
  apply hn
  exact (eq t).symm.trans (congrArg q (w.symm_apply_eq.mp e))



/-- Arbitrary relabelling of the entire vector space, with the loop at zero.
The label on zero is the unique unused label on the nonzero points. -/
theorem permuted (w : Points p r ≃ G) :
    let S := basisSums (points p r) (pointLists w)
    Nat.card G ≤ S.ncard + r ∧ (S ≠ Set.univ → Aperiodic S) := by
  classical
  intro S
  let H := periods S
  let W := projectedLists (QuotientAddGroup.mk' H) (pointLists w)
  have hb : Nat.card H * (1 + fibreRankSum (points p r) W) ≤ S.ncard + Nat.card H * r :=
    schrijverSeymour_all_fields (points p r) (pointLists w) pointBasis
      (fun _ => Set.finite_singleton _) (fun _ => Set.singleton_nonempty _)
  have hG : Nat.card G = p ^ r := by
    rw [← Nat.card_congr w, Nat.card_eq_fintype_card]
    simp [Points,ZMod.card]
  have hc := H.card_eq_card_quotient_mul_card_addSubgroup
  have hp := (Fact.out : p.Prime)
  obtain ⟨h,hle,hh⟩ := (Nat.dvd_prime_pow hp).mp (show Nat.card H ∣ p^r by
    rw [← hG,hc]; exact dvd_mul_left _ _)
  let m := Nat.card (G ⧸ H)
  have hm : m = p ^ (r-h) := by
    apply Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos h)
    rw [← pow_add, Nat.sub_add_cancel hle,← hh,← hG]
    exact hc.symm
  let := Fintype.ofFinite (G ⧸ H)
  let t := QuotientAddGroup.mk' H (w 0)
  have hl : m * (h+1) ≤ fibreRankSum (points p r) W + 1 := by
    have aux (g : G ⧸ H) : h+1 ≤ fibreRank (points p r) W g + (if g = t then 1 else 0) := by
      have H' := countCoset w H g h hh
      split
      · exact Nat.succ_le_succ H'.1
      · rename_i hg; exact H'.2 hg
    have ht := Finset.sum_le_sum (s := Finset.univ) (fun g _ => aux g)
    rw [Finset.sum_const,Finset.card_univ, smul_eq_mul, Finset.sum_add_distrib,
      Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _)] at ht
    unfold fibreRankSum
    rw [finsum_eq_sum_of_fintype]
    simpa only [m,Nat.card_eq_fintype_card] using ht
  by_cases hz : h = 0
  · rw [hz,pow_zero] at hh
    rw [hh,one_mul,one_mul] at hb
    rw [hh,mul_one] at hc
    rw [hz, zero_add,mul_one] at hl
    refine ⟨by change Nat.card G = m at hc; omega,fun _ a ha => ?_⟩
    have hsub : Subsingleton H := Nat.card_eq_one_iff_unique.mp hh |>.1
    exact congrArg Subtype.val (Subsingleton.elim (⟨a,ha⟩ : H) 0)
  have hm' : r-h < m := hm.symm ▸ Nat.lt_pow_self hp.one_lt
  have hm'' : h + (r-h) ≤ m*h := by
    have hx := Nat.mul_le_mul_left h (show r-h+1 ≤ m by omega)
    rw [mul_add,mul_one,mul_comm h m] at hx
    have := Nat.mul_le_mul_right (r-h) (show 1 ≤ h by omega)
    omega
  have hr : m + r ≤ 1 + fibreRankSum (points p r) W := by
    rw [mul_add,mul_one] at hl
    omega
  have hs := (Nat.mul_le_mul_left (Nat.card H) hr).trans hb
  rw [mul_add,mul_comm _ m,show m * Nat.card H = Nat.card G from hc.symm] at hs
  refine ⟨by omega, fun hne => ?_⟩
  have hlt := Set.ncard_lt_ncard (Set.ssubset_univ_iff.mpr hne)
  rw [Set.ncard_univ] at hlt
  omega
end Wild