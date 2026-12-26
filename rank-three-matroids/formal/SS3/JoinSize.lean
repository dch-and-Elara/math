import SS3.Divisor

/-! Order bounds for proper joins of finite additive subgroups. -/

namespace SS3

variable {G : Type*} [AddCommGroup G] [Finite G]

private theorem join_index_factors (X J : AddSubgroup G) (ht : ¬ J ≤ X)
    (hne : X ⊔ J ≠ ⊤) :
    2 ≤ X.relIndex (X ⊔ J) ∧ 2 ≤ (X ⊔ J : AddSubgroup G).index ∧
      Nat.card G = Nat.card X * X.relIndex (X ⊔ J) * (X ⊔ J : AddSubgroup G).index := by
  have hproper : X.addSubgroupOf (X ⊔ J) ≠ ⊤ := fun he =>
    ht (le_sup_right.trans (AddSubgroup.addSubgroupOf_eq_top.mp he))
  refine ⟨AddSubgroup.one_lt_index_of_ne_top hproper, AddSubgroup.one_lt_index_of_ne_top hne, ?_⟩
  rw [Nat.mul_assoc, AddSubgroup.relIndex_mul_index (le_sup_left : X ≤ X ⊔ J), X.card_mul_index]

/-- A chain from `X` to the join to the ambient group forces three factors in the group order. -/
theorem join_size_factors {X J : AddSubgroup G} (hx : 3 ≤ Nat.card X)
    (ht : ¬ J ≤ X) (hne : X ⊔ J ≠ ⊤) :
    ∃ a b c : ℕ, 3 ≤ a ∧ 2 ≤ b ∧ 2 ≤ c ∧ Nat.card G = a * b * c := by
  obtain ⟨hb, hc, hcard⟩ := join_index_factors X J ht hne
  exact ⟨Nat.card X, X.relIndex (X ⊔ J), (X ⊔ J : AddSubgroup G).index, hx, hb, hc, hcard⟩

/-- Two incomparable subgroups of order at least three with proper join force order at least 16. -/
theorem join_size_lower {X J : AddSubgroup G} (hx : 3 ≤ Nat.card X) (hj : 3 ≤ Nat.card J)
    (h : ¬ X ≤ J) (ht : ¬ J ≤ X) (hne : X ⊔ J ≠ ⊤) : 16 ≤ Nat.card G := by
  obtain ⟨hb, hc, hcard⟩ := join_index_factors X J ht hne
  by_cases hx4 : 4 ≤ Nat.card X
  · rw [hcard]
    exact Nat.mul_le_mul (Nat.mul_le_mul hx4 hb) hc
  · have hx3 : Nat.card X = 3 := by omega
    have hinf : Nat.card (X ⊓ J : AddSubgroup G) = 1 := by
      have hdvd := AddSubgroup.card_dvd_of_le (inf_le_left : X ⊓ J ≤ X)
      rw [hx3] at hdvd
      rcases (Nat.dvd_prime Nat.prime_three).mp hdvd with hd | hd
      · exact hd
      · have he : X ⊓ J = X := AddSubgroup.eq_of_le_of_card_ge inf_le_left (by rw [hx3, hd])
        exact (h (he ▸ (inf_le_right : X ⊓ J ≤ J))).elim
    have hjoin : Nat.card (X ⊔ J : AddSubgroup G) = 3 * Nat.card J := by
      simpa only [hinf, Nat.mul_one, hx3] using card_sup_mul_inf X J
    calc
      16 ≤ 3 * 3 * 2 := by decide
      _ ≤ 3 * Nat.card J * (X ⊔ J : AddSubgroup G).index :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_refl 3) hj) hc
      _ = Nat.card G := by rw [← hjoin, AddSubgroup.card_mul_index]

/-- A product of three factors greater than one cannot divide a product of two primes. -/
private theorem three_factors_not_dvd_prime_mul {a b c p q : ℕ}
    (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c) (hp : p.Prime) (hq : q.Prime) :
    ¬ a * b * c ∣ p * q := by
  intro hdvd
  obtain ⟨r, hr, hra⟩ := Nat.exists_prime_and_dvd (n := a) (by omega)
  have hprod : r * (b * c) ∣ p * q :=
    (Nat.mul_dvd_mul hra (dvd_rfl : b * c ∣ b * c)).trans (by simpa only [Nat.mul_assoc] using hdvd)
  have hr_dvd : r ∣ p * q := (Nat.dvd_mul_right r (b * c)).trans hprod
  obtain ⟨s, hs, hbc⟩ : ∃ s, s.Prime ∧ b * c ∣ s := by
    rcases hr.dvd_mul.mp hr_dvd with hp' | hq'
    · rw [(Nat.dvd_prime_two_le hp hr.two_le).mp hp'] at hprod
      exact ⟨q, hq, Nat.dvd_of_mul_dvd_mul_left hp.pos hprod⟩
    · rw [(Nat.dvd_prime_two_le hq hr.two_le).mp hq', Nat.mul_comm p q] at hprod
      exact ⟨p, hp, Nat.dvd_of_mul_dvd_mul_left hq.pos hprod⟩
  have hbs : b = s := (Nat.dvd_prime_two_le hs hb).mp ((Nat.dvd_mul_right b c).trans hbc)
  have hle : b * c ≤ s := Nat.le_of_dvd hs.pos hbc
  have htwo : b * 2 ≤ b * c := Nat.mul_le_mul_left b hc
  omega

/-- If the group order divides a product of two primes, a join strictly above `X` is the top. -/
theorem join_eq_top_of_card_dvd_prime_mul {X J : AddSubgroup G} {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hcard : Nat.card G ∣ p * q)
    (hx : 3 ≤ Nat.card X) (ht : ¬ J ≤ X) : X ⊔ J = ⊤ := by
  by_contra hne
  obtain ⟨a, b, c, ha, hb, hc, horder⟩ := join_size_factors hx ht hne
  exact three_factors_not_dvd_prime_mul (by omega) hb hc hp hq (horder ▸ hcard)

end SS3
