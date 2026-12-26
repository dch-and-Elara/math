import Mathlib.Data.Nat.Prime.Basic
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-! Least-prime-factor bounds and comparability in cyclic prime-power groups. -/

namespace SS3

variable {G : Type*} [AddCommGroup G] [Finite G]
variable {X J : AddSubgroup G}

/-- A nontrivial subgroup and the index of a strictly larger join are both
at least the least prime factor of the ambient group order. -/
theorem card_gap_minFac (hx : 1 < Nat.card X) (h : ¬ J ≤ X) :
    (Nat.card G).minFac ≤ Nat.card X ∧
      (Nat.card G).minFac * Nat.card X ≤ Nat.card (X ⊔ J : AddSubgroup G) := by
  let K := X ⊔ J
  have hproper : X.addSubgroupOf K ≠ ⊤ := fun he =>
    h (le_sup_right.trans (AddSubgroup.addSubgroupOf_eq_top.mp he))
  have hindex : 2 ≤ X.relIndex K := AddSubgroup.one_lt_index_of_ne_top hproper
  have hdvd : X.relIndex K ∣ Nat.card G :=
    (X.relIndex_dvd_card K).trans K.card_addSubgroup_dvd_card
  have hcard : X.relIndex K * Nat.card X = Nat.card K := by
    have hXK : X ≤ K := le_sup_left
    rw [← X.relIndex_mul_card K, inf_of_le_left hXK]
  exact ⟨Nat.minFac_le_of_dvd hx X.card_addSubgroup_dvd_card,
    (Nat.mul_le_mul_right _ (Nat.minFac_le_of_dvd hindex hdvd)).trans_eq hcard⟩

/-- A lower bound on the least prime factor of a multiple of the group order
also bounds both subgroup sizes. -/
theorem card_gap_divisor {n p : ℕ} (hdvd : Nat.card G ∣ n) (hn : 1 < n)
    (hp : p ≤ n.minFac) (hx : 1 < Nat.card X) (hnot : ¬ J ≤ X) :
    p ≤ Nat.card X ∧ p * Nat.card X ≤ Nat.card (X ⊔ J : AddSubgroup G) := by
  have hGpos := Nat.pos_of_dvd_of_pos hdvd (Nat.zero_lt_of_lt hn)
  have hG := hx.trans_le (Nat.le_of_dvd hGpos X.card_addSubgroup_dvd_card)
  have hmin : n.minFac ≤ (Nat.card G).minFac :=
    Nat.minFac_le_of_dvd (Nat.minFac_prime (ne_of_gt hG)).two_le ((Nat.minFac_dvd _).trans hdvd)
  obtain ⟨hX, hjoin⟩ := card_gap_minFac hx hnot
  have hp' := hp.trans hmin
  exact ⟨hp'.trans hX, (Nat.mul_le_mul_right _ hp').trans hjoin⟩

/-- Two incomparable subgroups cannot generate a cyclic group of prime-power order. -/
theorem distinct_join_not_cyclic_pp (h1 : ¬ X ≤ J) (h2 : ¬ J ≤ X)
    (hcy : IsAddCyclic (X ⊔ J : AddSubgroup G)) {p k : ℕ} (hp : p.Prime)
    (he : Nat.card (X ⊔ J : AddSubgroup G) = p ^ k) : False := by
  let K := X ⊔ J
  let : IsAddCyclic K := hcy
  let A := X.addSubgroupOf K
  let B := J.addSubgroupOf K
  have hdvdA : Nat.card A ∣ p ^ k := he ▸ A.card_addSubgroup_dvd_card
  have hdvdB : Nat.card B ∣ p ^ k := he ▸ B.card_addSubgroup_dvd_card
  obtain ⟨a, _, ha⟩ := (Nat.dvd_prime_pow hp).mp hdvdA
  obtain ⟨b, _, hb⟩ := (Nat.dvd_prime_pow hp).mp hdvdB
  have htransfer {P Q : AddSubgroup G} (hP : P ≤ K)
      (hPQ : P.addSubgroupOf K ≤ Q.addSubgroupOf K) : P ≤ Q := by
    intro x hx
    exact hPQ (show (⟨x, hP hx⟩ : K) ∈ P.addSubgroupOf K from hx)
  rcases le_total a b with hab | hba
  · have hAB : A ≤ B := IsAddCyclic.addSubgroup_le_iff_card_dvd.mpr (by
      rw [ha, hb]
      exact Nat.pow_dvd_pow p hab)
    exact h1 (htransfer le_sup_left hAB)
  · have hBA : B ≤ A := IsAddCyclic.addSubgroup_le_iff_card_dvd.mpr (by
      rw [ha, hb]
      exact Nat.pow_dvd_pow p hba)
    exact h2 (htransfer le_sup_right hBA)

end SS3
