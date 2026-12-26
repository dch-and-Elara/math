import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace Journal.TripleSum

open scoped BigOperators InnerProductSpace

private abbrev Index := Fin 25

private def offDiagonal (f : Index → Index → ℝ) : ℝ :=
  ∑ i, ∑ j ∈ Finset.univ.erase i, f i j

private def distinct (i j k : Index) : Prop := i ≠ j ∧ i ≠ k ∧ j ≠ k

private instance (i j k : Index) : Decidable (distinct i j k) :=
  inferInstanceAs (Decidable (i ≠ j ∧ i ≠ k ∧ j ≠ k))

private def ordered (f : Index → Index → Index → ℝ) : ℝ :=
  ∑ i, ∑ j, ∑ k, if distinct i j k then f i j k else 0

private theorem ordered_eq_erase (f : Index → Index → Index → ℝ) :
    ordered f = ∑ i, ∑ j ∈ Finset.univ.erase i, ∑ k ∈ (Finset.univ.erase i).erase j, f i j k := by
  have herase (i : Index) : Finset.univ.erase i = Finset.univ.filter (fun j => j ≠ i) := by
    ext j
    simp
  have herase₂ (i j : Index) :
      (Finset.univ.erase i).erase j = Finset.univ.filter (fun k => k ≠ i ∧ k ≠ j) := by
    ext k
    simp [and_comm]
  unfold ordered
  apply Finset.sum_congr rfl
  intro i _
  rw (occs := .pos [1]) [herase i]
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : j = i
  · subst j
    simp [distinct]
  · rw [ite_eq_left hj, herase₂, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro k _
    by_cases hk : k ≠ i ∧ k ≠ j
    · rw [ite_eq_left hk, ite_eq_left ⟨Ne.symm hj, hk.1.symm, hk.2.symm⟩]
    · rw [ite_eq_right hk, ite_eq_right (fun h : distinct i j k => hk ⟨h.2.1.symm, h.2.2.symm⟩)]

private theorem ordered_swap_first (f : Index → Index → Index → ℝ) :
    ordered (fun i j k => f j i k) = ordered f := by
  unfold ordered
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun k _ => ?_)))
  have h : distinct j i k ↔ distinct i j k := by
    constructor <;> rintro ⟨hij, hik, hjk⟩ <;> exact ⟨hij.symm, hjk, hik⟩
  exact ite_congr (propext h) (fun _ => rfl) (fun _ => rfl)

private theorem ordered_swap_last (f : Index → Index → Index → ℝ) :
    ordered (fun i j k => f i k j) = ordered f := by
  unfold ordered
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun k _ => ?_))
  have h : distinct i k j ↔ distinct i j k := by
    constructor <;> rintro ⟨hij, hik, hjk⟩ <;> exact ⟨hik, hij, hjk.symm⟩
  exact ite_congr (propext h) (fun _ => rfl) (fun _ => rfl)

private theorem ordered_add (f g : Index → Index → Index → ℝ) :
    ordered (fun i j k => f i j k + g i j k) = ordered f + ordered g := by
  simp only [ordered_eq_erase, Finset.sum_add_distrib]

private theorem ordered_mono {f g : Index → Index → Index → ℝ}
    (h : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → f i j k ≤ g i j k) : ordered f ≤ ordered g := by
  simp only [ordered_eq_erase]
  refine Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j hj => Finset.sum_le_sum (fun k hk => ?_)))
  exact h i j k (Finset.ne_of_mem_erase hj).symm
    (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)).symm (Finset.ne_of_mem_erase hk).symm

private theorem offDiagonal_const (c : ℝ) : offDiagonal (fun _ _ => c) = 600 * c := by
  simp [offDiagonal, Finset.card_erase_of_mem (Finset.mem_univ _), nsmul_eq_mul]
  ring

private theorem ordered_const (c : ℝ) : ordered (fun _ _ _ => c) = 13800 * c := by
  calc
    ordered (fun _ _ _ => c) = offDiagonal (fun _ _ => 23 * c) := by
      rw [ordered_eq_erase, offDiagonal]
      refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j hj => ?_))
      simp [Finset.card_erase_of_mem hj, Finset.card_erase_of_mem (Finset.mem_univ i), nsmul_eq_mul]
    _ = 13800 * c := by rw [offDiagonal_const]; ring

private theorem offDiagonal_add (f g : Index → Index → ℝ) :
    offDiagonal (fun i j => f i j + g i j) = offDiagonal f + offDiagonal g := by
  simp only [offDiagonal, Finset.sum_add_distrib]

private theorem sum_pair_split (f : Index → Index → ℝ) :
    (∑ i, ∑ j, f i j) = offDiagonal f + ∑ i, f i i := by
  simp only [offDiagonal, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ => (Finset.sum_erase_add _ _ (Finset.mem_univ i)).symm)

private theorem sum_triple_split (f : Index → Index → Index → ℝ) :
    (∑ i, ∑ j ∈ Finset.univ.erase i, ∑ k ∈ Finset.univ.erase i, f i j k) =
      ordered f + offDiagonal (fun i j => f i j j) := by
  simp only [ordered_eq_erase, offDiagonal, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl
    (fun j hj => (Finset.sum_erase_add _ _ hj).symm))

private theorem offDiagonal_neg {f : Index → Index → ℝ}
    (h : ∀ i j, i ≠ j → f i j < 0) : offDiagonal f < 0 := by
  unfold offDiagonal
  calc
    _ < ∑ _ : Index, (0 : ℝ) := by
      apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
      intro i _
      have hn : (Finset.univ.erase i).Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ i)]
        simp
      simpa only [Finset.sum_const_zero] using
        (Finset.sum_lt_sum_of_nonempty hn (g := fun _ => (0 : ℝ))
          (fun j hj => h i j (Finset.ne_of_mem_erase hj).symm))
    _ = 0 := by simp

private theorem ordered_bound (f : Index → Index → Index → ℝ) (c : ℝ)
    (h : ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
      f i j k + f i k j + f j i k + f j k i + f k i j + f k j i ≤ 6 * c) :
    ordered f ≤ 13800 * c := by
  have ht := ordered_mono h
  have h₁ := ordered_swap_last f
  have h₂ := ordered_swap_first f
  have h₃ := (ordered_swap_first (fun i j k => f i k j)).trans h₁
  have h₄ := (ordered_swap_last (fun i j k => f j i k)).trans h₂
  have h₅ := (ordered_swap_last (fun i j k => f j k i)).trans h₃
  simp only [ordered_add, h₁, h₂, h₃, h₄, h₅, ordered_const] at ht
  linarith

private theorem gram_three_nonneg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p q r : E) (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hr : ‖r‖ = 1) :
    0 ≤ 1 + 2 * ⟪p, q⟫_ℝ * ⟪p, r⟫_ℝ * ⟪q, r⟫_ℝ -
      ⟪p, q⟫_ℝ ^ 2 - ⟪p, r⟫_ℝ ^ 2 - ⟪q, r⟫_ℝ ^ 2 := by
  let v : Fin 3 → E := ![p, q, r]
  have hdet := (Matrix.posSemidef_gram ℝ v).det_nonneg
  have hpq : ⟪q, p⟫_ℝ = ⟪p, q⟫_ℝ := real_inner_comm _ _
  have hpr : ⟪r, p⟫_ℝ = ⟪p, r⟫_ℝ := real_inner_comm _ _
  have hqr : ⟪r, q⟫_ℝ = ⟪q, r⟫_ℝ := real_inner_comm _ _
  rw [Matrix.det_fin_three] at hdet
  simp [v, hp, hq, hr, hpq, hpr, hqr] at hdet
  nlinarith only [hdet]

/-- Exclude a 25-point separated unit-sphere configuration given the two
    positivity conditions and the pair and triple certificate inequalities. -/
theorem exclude (x : Fin 25 → EuclideanSpace ℝ (Fin 4)) (hu : ∀ i, ‖x i‖ = 1)
    (hsep : ∀ i j, i ≠ j → 1 ≤ dist (x i) (x j)) (P : ℝ → ℝ) (B : ℝ → ℝ → ℝ → ℝ) (c : ℝ)
    (hp : 0 ≤ ∑ i, ∑ j, P ⟪x i, x j⟫_ℝ)
    (hb : ∀ i, 0 ≤ ∑ j ∈ Finset.univ.erase i, ∑ k ∈ Finset.univ.erase i,
      B ⟪x i, x j⟫_ℝ ⟪x i, x k⟫_ℝ ⟪x j, x k⟫_ℝ)
    (hpair : ∀ u : ℝ, -1 ≤ u → u ≤ 1 / 2 → B u u 1 + P u + P 1 / 24 + 23 * c < 0)
    (htr : ∀ u v w : ℝ, -1 ≤ u → u ≤ 1 / 2 → -1 ≤ v → v ≤ 1 / 2 → -1 ≤ w → w ≤ 1 / 2 →
      0 ≤ 1 + 2 * u * v * w - u ^ 2 - v ^ 2 - w ^ 2 →
      B u v w + B v u w + B u w v + B w u v + B v w u + B w v u ≤ 6 * c) : False := by
  let t (i j : Index) := ⟪x i, x j⟫_ℝ
  let f (i j k : Index) := B (t i j) (t i k) (t j k)
  have hsym (i j : Index) : t j i = t i j := real_inner_comm _ _
  have hdiag (i : Index) : t i i = 1 := by
    simp [t, hu i]
  have hlo (i j : Index) : -1 ≤ t i j := by
    have h := abs_real_inner_le_norm (x i) (x j)
    rw [hu i, hu j, mul_one] at h
    exact (abs_le.mp h).1
  have hhi (i j : Index) (hij : i ≠ j) : t i j ≤ 1 / 2 := by
    have h := pow_le_pow_left₀ zero_le_one (hsep i j hij) 2
    rw [one_pow, dist_eq_norm, norm_sub_sq_real, hu i, hu j] at h
    change ⟪x i, x j⟫_ℝ ≤ 1 / 2
    linarith
  have htriples : ordered f ≤ 13800 * c := by
    apply ordered_bound
    intro i j k hij hik hjk
    have h := htr (t i j) (t i k) (t j k) (hlo i j) (hhi i j hij) (hlo i k) (hhi i k hik)
      (hlo j k) (hhi j k hjk) (gram_three_nonneg (x i) (x j) (x k) (hu i) (hu j) (hu k))
    simpa only [f, hsym i j, hsym i k, hsym j k] using h
  have hB : 0 ≤ ordered f + offDiagonal (fun i j => f i j j) := by
    rw [← sum_triple_split]
    exact Finset.sum_nonneg (fun i _ => hb i)
  have hP : 0 ≤ offDiagonal (fun i j => P (t i j)) + 25 * P 1 := by
    change 0 ≤ ∑ i, ∑ j, P (t i j) at hp
    rw [sum_pair_split] at hp
    simpa [hdiag, nsmul_eq_mul] using hp
  have hneg : offDiagonal (fun i j => f i j j + P (t i j) + P 1 / 24 + 23 * c) < 0 := by
    apply offDiagonal_neg
    intro i j hij
    simpa only [f, hdiag] using hpair (t i j) (hlo i j) (hhi i j hij)
  -- The 600 ordered pairs contribute 25 copies of `P 1` and 13800 copies of `c`.
  simp only [offDiagonal_add, offDiagonal_const] at hneg
  linarith

end Journal.TripleSum

#print axioms Journal.TripleSum.exclude
