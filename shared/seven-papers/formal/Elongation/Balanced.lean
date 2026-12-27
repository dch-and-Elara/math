import Elongation.Extend

namespace Seven.Elongation
open scoped Classical
noncomputable section

def bound (k t a b : ℕ) := min (3*k*t) (3*t+min a b)
variable {k t a b : ℕ}

theorem balanced (hk : 2 ≤ k) (ht : 0 < t) (a b : ℕ) :
    ∃ (I : Type) (_ : Fintype I) (p : I → Ground k t → Prop) (h : ℕ),
      0 < h ∧ (∀ i, valid a b (p i)) ∧ (∀ i, mass (p i) = bound k t a b) ∧
      ∀ z, (∑ i, if p i z then 1 else 0 : ℕ) = h := by
  let l := 3*k*t - 3*t
  let d := bound k t a b - 3*t
  have lt : 3*t < 3*k*t := Nat.mul_lt_mul_of_pos_right (by omega) ht
  have hl : 0 < l := by unfold l; omega
  have hd : d ≤ l := by unfold l d bound; omega
  have pad (x : Samples k) := cycle_extend (stars x : Ground k t → Prop) hl
    (by rw [card_ground hk,star_mass]) hd
  choose p sub sz freq using pad
  let h := (l-d) * (2*(k-1)) + Fintype.card (Samples k) * d
  refine ⟨Samples k × Fin l, inferInstance, fun i => p i.1 i.2, h, ?_, ?_, ?_, ?_⟩
  · unfold h
    rw [sample_count hk]
    have pos : 0 < k-1 := by omega
    by_cases ho : d = 0
    · rw [ho,Nat.sub_zero]
      positivity
    · have : 0 < d := by omega
      positivity
  · rintro ⟨x,j⟩
    apply valid_extension x _ (sub x j)
    rw [sz,star_mass]
    unfold d bound
    omega
  · rintro ⟨x,j⟩
    rw [sz,star_mass]
    unfold d bound
    omega
  · intro z
    rw [Fintype.sum_prod_type]
    have split (x : Samples k) : (if stars x z then l else d) =
        (l-d) * (if stars x z then 1 else 0) + d := by
      by_cases hx : stars x z <;> simp [hx]; omega
    simp only [freq,split,Finset.sum_add_distrib,← Finset.mul_sum,star_frequency hk,
      Finset.sum_const,Finset.card_univ,smul_eq_mul]
    rfl

#print axioms balanced
end
end Seven.Elongation
