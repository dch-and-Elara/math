import SS3.Model
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.GroupTheory.Index

/-! Divisibility for invariant profiles and cardinalities of joins of period groups. -/

open Journal.Weights

namespace SS3

variable {G : Type*} [AddCommGroup G]

/-- An invariant profile contributes the same value at every point of each coset. -/
theorem invariant_dvd [Finite G] (H : AddSubgroup G) (R : G → ℕ)
    (h : Invariant H R) : Nat.card H ∣ total R := by
  let q := QuotientAddGroup.mk' H
  let a : G ⧸ H → ℕ := fun y => R (Quotient.out y)
  refine ⟨total a, ?_⟩
  unfold total
  calc
    (∑ᶠ g : G, R g) = ∑ᶠ g : G, a (q g) := by
      apply finsum_congr
      intro g
      have hq : q (Quotient.out (q g)) = q g := Quotient.out_eq' (q g)
      obtain ⟨t, ht, hrep⟩ := (QuotientAddGroup.mk'_eq_mk' H).mp hq
      exact (congrArg R hrep).symm.trans (h _ t ht)
    _ = Nat.card H * (∑ᶠ y : G ⧸ H, a y) := finsum_quotient H a

/-- Invariance under two subgroups implies invariance under their join. -/
theorem invariant_sup [Finite G] (H K : AddSubgroup G) (R : G → ℕ)
    (h : Invariant H R) (k : Invariant K R) : Invariant (H ⊔ K) R := by
  intro x t ht
  obtain ⟨a, ha, b, hb, rfl⟩ := AddSubgroup.mem_sup.mp ht
  rw [← add_assoc, k (x + a) b hb, h x a ha]

/-- The product of the orders of two subgroups equals that of their join and intersection. -/
theorem card_sup_mul_inf [Finite G] (X J : AddSubgroup G) :
    Nat.card (X ⊔ J : AddSubgroup G) * Nat.card (X ⊓ J : AddSubgroup G) =
      Nat.card X * Nat.card J := by
  have hsup : J.relIndex X * Nat.card J = Nat.card (X ⊔ J : AddSubgroup G) := by
    simpa only [inf_of_le_left (le_sup_right : J ≤ X ⊔ J), AddSubgroup.relIndex_sup_right] using
      J.relIndex_mul_card (X ⊔ J)
  calc
    Nat.card (X ⊔ J : AddSubgroup G) * Nat.card (X ⊓ J : AddSubgroup G) =
        (J.relIndex X * Nat.card (J ⊓ X : AddSubgroup G)) * Nat.card J := by
      rw [← hsup, inf_comm J X, Nat.mul_right_comm]
    _ = Nat.card X * Nat.card J := by rw [J.relIndex_mul_card X]

/-- Joining an order-two subgroup with a subgroup that does not contain it doubles the order. -/
theorem two_dvd_sup_order [Finite G] (X J : AddSubgroup G) (hX : Nat.card X = 2)
    (h : ¬ X ≤ J) : Nat.card (X ⊔ J : AddSubgroup G) = 2 * Nat.card J := by
  have hinf : Nat.card (X ⊓ J : AddSubgroup G) = 1 := by
    have hdvd := AddSubgroup.card_dvd_of_le (inf_le_left : X ⊓ J ≤ X)
    rw [hX] at hdvd
    rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with hc | hc
    · exact hc
    · have he : X ⊓ J = X := AddSubgroup.eq_of_le_of_card_ge inf_le_left (by rw [hX, hc])
      exact (h (he ▸ (inf_le_right : X ⊓ J ≤ J))).elim
  simpa only [hinf, Nat.mul_one, hX] using card_sup_mul_inf X J

/-- A set preserved by the translations in `H` has cardinality divisible by the order of `H`. -/
theorem card_dvd_of_periods [Finite G] (H : AddSubgroup G) (S : Set G)
    (h : H ≤ periods S) : Nat.card H ∣ S.ncard :=
  (AddSubgroup.card_dvd_of_le h).trans ⟨_, ncard_eq_card_periods_mul S⟩

end SS3
