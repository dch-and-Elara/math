import Apps.Corank
import Apps.Shape
import Apps.PrimeSize

open Set Journal.Weights

namespace SS3

variable {E G : Type*} [Finite E] [AddCommGroup G] [Finite G]

/-- A singleton counterexample over an odd-order group has rank at least four,
corank at least twelve, and at least sixteen ground elements. -/
theorem singleton_odd_failure_size (M : Matroid E) (w : E → G)
    (hodd : Odd (Nat.card G)) (hf : ¬ Bound M (fun e => {w e})) :
    4 ≤ rank M ∧ 12 ≤ rank M✶ ∧ 16 ≤ M.E.ncard := by
  let W : E → Set G := fun e => {w e}
  let H := periods (sums M W)
  have hv : Valid W := fun e => ⟨w e, mem_singleton _⟩
  obtain ⟨X, J, hX, _, hJX, hsize⟩ := (obstruction_of_failure hv hf).size
  have hdvd : Nat.card (G ⧸ H) ∣ Nat.card G := H.card_quotient_dvd_card
  have hG : 1 < Nat.card G :=
    hX.trans_le (Nat.le_of_dvd Nat.card_pos (X.card_addSubgroup_dvd_card.trans hdvd))
  have hmin : 3 ≤ (Nat.card G).minFac := by
    have htwo := (Nat.minFac_prime (ne_of_gt hG)).two_le
    have hne : (Nat.card G).minFac ≠ 2 :=
      fun he => hodd.not_two_dvd_nat ((Nat.minFac_eq_two_iff _).mp he)
    omega
  obtain ⟨hX_lower, hjoin_lower⟩ := card_gap_divisor hdvd hG hmin hX hJX
  have hcount : 12 ≤ effectiveCount M W := calc
    12 = 3 * 3 + 3 := by decide
    _ ≤ 3 * Nat.card X + Nat.card X :=
      Nat.add_le_add (Nat.mul_le_mul_left 3 hX_lower) hX_lower
    _ ≤ Nat.card (X ⊔ J : AddSubgroup (G ⧸ H)) + Nat.card X :=
      Nat.add_le_add_right hjoin_lower _
    _ ≤ effectiveCount M W := hsize
  have hfail : ¬ (1 + effectiveMass M W ≤ effectiveCount M W + rank M) :=
    fun h => hf (bound_of_effective h)
  have hmass : effectiveMass M W ≤ rank M + rank M✶ := corank_mass_bound M w
  have hcorank : 12 ≤ rank M✶ := by omega
  have hrank := (singleton_failure_size M w hf).1
  have hground := rank_add_dual_rank M
  exact ⟨hrank, hcorank, by omega⟩

/-- Over an odd-order group the singleton bound holds at corank at most eleven. -/
theorem singleton_bound_odd_corank (M : Matroid E) (w : E → G)
    (hodd : Odd (Nat.card G)) (h : rank M✶ ≤ 11) : Bound M (fun e => {w e}) := by
  by_contra hf
  have hcorank := (singleton_odd_failure_size M w hodd hf).2.1
  omega

end SS3
