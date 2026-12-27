import Network.SourceLinearCosts

namespace Network.Source
open Set Relation

variable {K : Set ℝ}

/-- Arbitrarily long exact arithmetic progressions may have arbitrarily
    small step size. Only their length enters the dimension contradiction. -/
theorem progression_full (h : ∀ n : ℕ, 0 < n → ∃ a r : ℝ, 0 < r ∧
    ∀ i : ℕ, i ≤ n → a + i*r ∈ K) : assouadDim K = 1 := by
  have hle : assouadDim K ≤ 1 := csInf_le ⟨0,fun _ h => h.1⟩ ⟨zero_le_one,assouad_cover_one K⟩
  apply le_antisymm hle
  by_contra! hh
  obtain ⟨u,hu,hu'⟩ := exists_between hh
  obtain ⟨hu₀,hc⟩ := assouad_cover_above hu
  obtain ⟨D,hD,hD'⟩ := subcritical_chain_bound hu₀ hu' hc
  obtain ⟨n,hn⟩ := exists_nat_gt D
  have hn' : 0 < n := by exact_mod_cast (zero_lt_one.trans_le hD).trans hn
  obtain ⟨a,r,hr,ha⟩ := h n hn'
  let x (i : ℕ) (hi : i ≤ n) : K := ⟨a+i*r,ha i hi⟩
  have he (i : ℕ) (hi : i ≤ n) : ChainAt r (x 0 (Nat.zero_le n)) (x i hi) := by
    induction i with
    | zero => exact ReflTransGen.refl
    | succ i ih =>
      refine ReflTransGen.tail (ih (by omega)) ?_
      dsimp only [x]
      rw [Real.dist_eq,Nat.cast_succ,show a+i*r-(a+(i+1:ℝ)*r) = -r by ring,
        abs_neg,abs_of_pos hr]
  have hh' := hD' r hr _ _ (he n le_rfl)
  dsimp only [x] at hh'
  rw [Real.dist_eq,Nat.cast_zero,zero_mul,add_zero,show a - (a+n*r) = -(n*r) by ring,
    abs_neg,abs_of_nonneg (by positivity)] at hh'
  exact (mul_lt_mul_of_pos_right hn hr).not_ge hh'

theorem interval_full {l u : ℝ} (h : l < u) (hs : Icc l u ⊆ K) : assouadDim K = 1 := by
  apply progression_full
  intro n hn
  have hn' := Nat.cast_pos (α := ℝ) |>.mpr hn
  have hr := div_pos (sub_pos.mpr h) hn'
  refine ⟨l,(u-l)/n,hr,fun i hi => hs ⟨le_add_of_nonneg_right (by positivity),?_⟩⟩
  have he := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hi) hr.le
  rw [mul_div_cancel₀ _ hn'.ne'] at he
  linarith

#print axioms Network.Source.progression_full
#print axioms Network.Source.interval_full
end Network.Source
