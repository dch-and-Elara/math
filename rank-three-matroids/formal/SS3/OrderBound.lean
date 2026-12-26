import SS3.Join
import SS3.JoinSize
import SS3.Minimum
import SS3.PrimeBound

/-! The rank-three bound under restrictions on the order of the period quotient. -/

open Journal.Weights

namespace SS3

variable {E G : Type*} [Finite E] [AddCommGroup G] [Finite G]

/-- A bad instance has two incomparable actual subgroups of order at least three with proper join. -/
theorem Bad.card_ge_sixteen {M : Matroid E} {W : E → Set G} (hb : Bad M W) :
    16 ≤ Nat.card G := by
  obtain ⟨X, hX⟩ := hb.exists_minimum
  obtain ⟨J, hJ, h, ht⟩ := hX.exists_crossing hb
  exact join_size_lower (hb.order_ge_three hX.1) (hb.order_ge_three hJ) h ht
    (hb.join_ne_top hX.1 hJ)

/-- The bound holds when the order of the period quotient is less than sixteen. -/
theorem bound_small_order_on_period_quotient (M : Matroid E) (W : E → Set G)
    (hr : rank M ≤ 3) (hc : Nat.card (G ⧸ periods (sums M W)) < 16) : Bound M W := by
  apply bound_of_no_bad_on_period_quotient M W hr
  intro N V hb
  exact (not_lt_of_ge hb.card_ge_sixteen) hc

/-- The bound holds when the order of the ambient group is less than sixteen. -/
theorem bound_small_order (M : Matroid E) (W : E → Set G)
    (hr : rank M ≤ 3) (hc : Nat.card G < 16) : Bound M W := by
  have hquot := (periods (sums M W)).card_quotient_dvd_card
  exact bound_small_order_on_period_quotient M W hr ((Nat.le_of_dvd Nat.card_pos hquot).trans_lt hc)

/-- The bound holds when the period quotient has order dividing a product of two primes. -/
theorem bound_order_dvd_two_primes_on_period_quotient (M : Matroid E) (W : E → Set G)
    (hr : rank M ≤ 3) {p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hc : Nat.card (G ⧸ periods (sums M W)) ∣ p * q) : Bound M W := by
  apply bound_of_no_bad_on_period_quotient M W hr
  intro N V hb
  obtain ⟨X, hX⟩ := hb.exists_minimum
  obtain ⟨J, hJ, _, ht⟩ := hX.exists_crossing hb
  exact hb.join_ne_top hX.1 hJ
    (join_eq_top_of_card_dvd_prime_mul hp hq hc (hb.order_ge_three hX.1) ht)

/-- The bound holds when the ambient group has order dividing a product of two primes. -/
theorem bound_order_dvd_two_primes (M : Matroid E) (W : E → Set G)
    (hr : rank M ≤ 3) {p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hc : Nat.card G ∣ p * q) : Bound M W :=
  bound_order_dvd_two_primes_on_period_quotient M W hr hp hq
    ((periods (sums M W)).card_quotient_dvd_card.trans hc)

end SS3
