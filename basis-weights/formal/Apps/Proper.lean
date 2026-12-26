import Apps.Shape
import Apps.PrimeSize

/-! Any-rank bounds from proper subgroups of the actual period quotient. -/

open Journal.Weights

namespace SS3

variable {G E : Type*} [AddCommGroup G] [Finite G] [Finite E]
variable {M : Matroid E} {W : E → Set G}

/-- Failure forces two incomparable subgroups with a proper join in the period quotient. -/
theorem proper_join_of_failure (hv : Valid W) (hf : ¬ Bound M W) :
    ∃ X J : AddSubgroup (G ⧸ periods (sums M W)),
      1 < Nat.card X ∧ ¬ X ≤ J ∧ ¬ J ≤ X ∧ X ⊔ J < ⊤ := by
  obtain ⟨X, J, hx, h1, h2, hsize⟩ := (obstruction_of_failure hv hf).size
  refine ⟨X, J, hx, h1, h2, lt_of_le_of_ne le_top ?_⟩
  intro htop
  have hle := Set.ncard_le_card (periodQuotient (sums M W) '' sums M W)
  rw [htop, AddSubgroup.card_top] at hsize
  omega

/-- The bound holds if every proper subgroup of the period quotient is cyclic of prime-power order. -/
theorem bound_of_proper_quotient_subgroups_cyclic_prime_power (hv : Valid W)
    (hcyclic : ∀ K : AddSubgroup (G ⧸ periods (sums M W)), K < ⊤ →
      IsAddCyclic K ∧ ∃ p k : ℕ, p.Prime ∧ Nat.card K = p ^ k) : Bound M W := by
  by_contra hf
  obtain ⟨X, J, _, h1, h2, hproper⟩ := proper_join_of_failure hv hf
  obtain ⟨hcy, p, k, hp, he⟩ := hcyclic (X ⊔ J) hproper
  exact distinct_join_not_cyclic_pp h1 h2 hcy hp he

private theorem bound_of_card_lt_minFac_cube_of_quotient_dvd (hv : Valid W) {n : ℕ}
    (hn : 0 < n) (hdvd : Nat.card (G ⧸ periods (sums M W)) ∣ n)
    (hc : n < n.minFac ^ 3) : Bound M W := by
  by_contra hf
  obtain ⟨X, J, hx, _, h2, hproper⟩ := proper_join_of_failure hv hf
  let K := X ⊔ J
  have hn1 : 1 < n := hx.trans_le (Nat.le_of_dvd hn (X.card_addSubgroup_dvd_card.trans hdvd))
  obtain ⟨hX, hK⟩ := card_gap_divisor hdvd hn1 (le_refl n.minFac) hx h2
  have hindex : n.minFac ≤ K.index := Nat.minFac_le_of_dvd
    (AddSubgroup.one_lt_index_of_ne_top hproper.ne) (K.index_dvd_card.trans hdvd)
  have hcube : n.minFac ^ 3 ≤ Nat.card (G ⧸ periods (sums M W)) := calc
    n.minFac ^ 3 = (n.minFac * n.minFac) * n.minFac := by rw [pow_succ, pow_two]
    _ ≤ Nat.card K * K.index :=
      Nat.mul_le_mul ((Nat.mul_le_mul_left _ hX).trans hK) hindex
    _ = Nat.card (G ⧸ periods (sums M W)) := K.card_mul_index
  exact (not_lt_of_ge (hcube.trans (Nat.le_of_dvd hn hdvd))) hc

/-- The bound holds when the period quotient has order less than the cube of its least prime factor. -/
theorem bound_of_period_quotient_card_lt_minFac_cube (hv : Valid W)
    (hc : let n := Nat.card (G ⧸ periods (sums M W)); n < n.minFac ^ 3) : Bound M W :=
  bound_of_card_lt_minFac_cube_of_quotient_dvd hv Nat.card_pos dvd_rfl hc

/-- The bound holds when the ambient order is less than the cube of its least prime factor. -/
theorem bound_of_card_lt_minFac_cube (hv : Valid W)
    (hc : Nat.card G < (Nat.card G).minFac ^ 3) : Bound M W :=
  bound_of_card_lt_minFac_cube_of_quotient_dvd hv Nat.card_pos
    (periods (sums M W)).card_quotient_dvd_card hc

end SS3
