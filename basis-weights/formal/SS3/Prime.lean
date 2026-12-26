import SS3.Model
import SS3.Local
import Mathlib.GroupTheory.SpecificGroups.Cyclic

open Journal.Weights

namespace SS3

variable {E G : Type*} [AddCommGroup G]

/-- A common nonzero element of the actual period subgroups rules out a bad model. -/
theorem no_bad_of_common_actual_period {M : Matroid E} {W : E → Set G}
    (hb : Bad M W) (hcommon : ∃ h : G, h ≠ 0 ∧ ∀ J, Actual M W J → h ∈ J) : False := by
  obtain ⟨h, hne, hh⟩ := hcommon
  have hr : 0 < rank M := by rw [hb.rank_eq]; decide
  exact hne (common_period_eq_zero M W hr hb.aper h
    (fun e he => hh (periods (W e)) ⟨e, he, rfl⟩))

/-- A cyclic group of order `p ^ k` with `k ≠ 0` has a nonzero element
contained in every nontrivial additive subgroup. -/
theorem exists_common_nonzero_of_cyclic_prime_power [IsAddCyclic G] {p k : ℕ}
    (hp : Nat.Prime p) (hk : k ≠ 0) (hc : Nat.card G = p ^ k) :
    ∃ h : G, h ≠ 0 ∧ ∀ J : AddSubgroup G, J ≠ ⊥ → h ∈ J := by
  have : Finite G := Nat.finite_of_card_ne_zero (by rw [hc]; exact pow_ne_zero _ hp.ne_zero)
  have hpdvd : p ∣ Nat.card G := by rw [hc]; exact dvd_pow_self p hk
  let P : AddSubgroup G := (nsmulAddMonoidHom p).ker
  have hP : Nat.card P = p :=
    (IsAddCyclic.card_nsmulAddMonoidHom_ker G p).trans (Nat.gcd_eq_right hpdvd)
  have : Nontrivial P := Finite.one_lt_card_iff_nontrivial.mp (by rw [hP]; exact hp.one_lt)
  obtain ⟨h, hne⟩ := exists_ne (0 : P)
  refine ⟨(h : G), fun hz => hne (Subtype.ext hz), ?_⟩
  intro J hJ
  have hdvd := J.card_addSubgroup_dvd_card
  rw [hc] at hdvd
  obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow hp).mp hdvd
  have hjne : j ≠ 0 := by
    intro hj0
    exact hJ (J.eq_bot_iff_card.mpr (by simp [hj, hj0]))
  have hle : P ≤ J := IsAddCyclic.addSubgroup_le_iff_card_dvd.mpr (by
    rw [hP, hj]
    exact dvd_pow_self p hjne)
  exact hle h.property

/-- A cyclic prime-power ambient group rules out a bad model when every
actual period subgroup has cardinality greater than one. -/
theorem no_bad_cyclic_prime_power {M : Matroid E} {W : E → Set G}
    (hb : Bad M W) (hn : ∀ J, Actual M W J → 1 < Nat.card J)
    [IsAddCyclic G] {p k : ℕ} (hp : Nat.Prime p) (hc : Nat.card G = p ^ k) : False := by
  have hk : k ≠ 0 := by
    intro hk0
    have : M.RankPos := (Matroid.rankPos_iff M).mpr fun hbase => by
      have hr := hb.rank_eq
      simp [rank, ← hbase.encard_eq_eRank] at hr
    obtain ⟨e, he⟩ := M.exists_isNonloop
    have hJ := hn (periods (W e)) ⟨e, he, rfl⟩
    have hc1 : Nat.card G = 1 := by simpa [hk0] using hc
    have : Finite G := Nat.finite_of_card_ne_zero (by simp [hc1])
    have hle : Nat.card (periods (W e)) ≤ Nat.card G :=
      Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
    omega
  obtain ⟨h, hne, hh⟩ := exists_common_nonzero_of_cyclic_prime_power hp hk hc
  refine no_bad_of_common_actual_period hb ⟨h, hne, fun J hJ => hh J ?_⟩
  intro hbot
  exact (Nat.ne_of_gt (hn J hJ)) (J.eq_bot_iff_card.mp hbot)

end SS3
