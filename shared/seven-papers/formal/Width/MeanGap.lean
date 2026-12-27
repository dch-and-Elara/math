import Width.Mean

open scoped BigOperators

namespace Width

/-- A fixed upper bound on the mean log width forces at least half of the
    cuts to have width below one fixed threshold. -/
theorem meanLogWidth_forces_narrow (K : ℝ) :
    ∃ W : ℕ, 1 ≤ W ∧ ∀ (n : ℕ) (width : ℕ → ℕ), meanLogWidth n width ≤ K →
      (1/2 : ℝ) * (n+1 : ℝ) ≤
        (((Finset.range (n+1)).filter fun i => width i ≤ W).card : ℝ) := by
  let a := max 0 K + 1
  have ha : 0 < a := by dsimp [a]; linarith [le_max_left (0 : ℝ) K]
  have hKa : K < a := by dsimp [a]; linarith [le_max_right (0 : ℝ) K]
  obtain ⟨m, hm⟩ := exists_nat_gt (Real.exp (2*a))
  let W := m+1
  have hW : 1 ≤ W := Nat.succ_le_succ (Nat.zero_le m)
  have hWp : 0 < (W : ℝ) := Nat.cast_pos.mpr hW
  have hlog : 2*a ≤ Real.log (W : ℝ) :=
    (Real.le_log_iff_exp_le hWp).mpr (hm.le.trans (Nat.cast_le.mpr (Nat.le_succ m)))
  refine ⟨W,hW,fun n width hmean => ?_⟩
  let cuts := Finset.range (n+1)
  let narrow := cuts.filter (fun i => width i ≤ W)
  let wide := cuts.filter (fun i => ¬ width i ≤ W)
  have hcard : (narrow.card : ℝ) + (wide.card : ℝ) = (n+1 : ℝ) := by
    have h : narrow.card + wide.card = cuts.card :=
      cuts.card_filter_add_card_filter_not (fun i => width i ≤ W)
    rw [show cuts.card = n+1 from Finset.card_range (n+1)] at h
    exact_mod_cast h
  have hlower : (wide.card : ℝ) * (2*a) ≤ ∑ i ∈ cuts, Real.log (width i : ℝ) := calc
    _ = ∑ _i ∈ wide, 2*a := by simp [nsmul_eq_mul]
    _ ≤ ∑ i ∈ wide, Real.log (width i : ℝ) := Finset.sum_le_sum fun i hi =>
      hlog.trans (Real.log_le_log hWp (Nat.cast_le.mpr
        (le_of_lt (lt_of_not_ge (Finset.mem_filter.mp hi).2))))
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun i _ _ => Real.log_natCast_nonneg (width i))
  have hden : 0 < (n+1 : ℝ) := by positivity
  have hupp : (∑ i ∈ cuts, Real.log (width i : ℝ)) ≤ K*(n+1 : ℝ) :=
    (div_le_iff₀ hden).mp hmean
  have hwide : (wide.card : ℝ) ≤ (n+1 : ℝ)/2 := by
    apply (mul_le_mul_iff_of_pos_right ha).mp
    calc
      _ = ((wide.card : ℝ)*(2*a))/2 := by ring
      _ ≤ (K*(n+1 : ℝ))/2 := by linarith [hlower.trans hupp]
      _ ≤ (a*(n+1 : ℝ))/2 := by
        linarith [mul_le_mul_of_nonneg_right hKa.le hden.le]
      _ = _ := by ring
  change (1/2 : ℝ) * (n+1 : ℝ) ≤ (narrow.card : ℝ)
  linarith

/-- The uniform rate gap in 3163 §5(1) under a bounded mean log width. -/
theorem bounded_mean_log_width_gap {A H : Type*} [Fintype A] [Fintype H]
    (ts : ThetaGauge.TarskiSeidenberg.{0}) {r : A → A → Prop} {τ : ℝ}
    (Rep : AlphabetRepresentation (H := H) r τ) (hr : ∀ a, r a a)
    (hτ : 0 < τ) (hc : ConjugateAbove τ) (K : ℝ) :
    ∃ C R : ℝ, 0 < C ∧ 0 < R ∧ R < τ ∧
      ∀ (S : Type*) [Fintype S] (E : Edges A S) (n : ℕ) (s t : S), Code r E n s t →
      meanLogWidth n (fun i => Fintype.card (CutState E n s t i)) ≤ K →
      (Fintype.card (AcceptedWord E n s t) : ℝ) ≤ C * R^n := by
  obtain ⟨W,hW,hw⟩ := meanLogWidth_forces_narrow K
  obtain ⟨C,R,hC,hR,hRτ,hgap⟩ :=
    fixed_width_density_gap ts Rep hr hτ hc (by norm_num : (0 : ℝ) < 1/2) W hW
  refine ⟨C,R,hC,hR,hRτ,?_⟩
  intro S _ E n s t hcode hmean
  apply hgap S E n s t hcode
  simpa only [narrowCuts] using hw n _ hmean

#print axioms meanLogWidth_forces_narrow
#print axioms bounded_mean_log_width_gap

end Width
