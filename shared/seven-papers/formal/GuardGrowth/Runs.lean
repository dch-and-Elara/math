import GuardGrowth.Bounds

namespace Width.GuardGrowth

open scoped BigOperators Matrix Classical

def defects (bad : ℕ → Bool) (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range n, if bad i then 1 else 0

def badRuns (bad : ℕ → Bool) (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range n, if !bad i && bad (i + 1) then 1 else 0

def touched (bad : ℕ → Bool) (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range n, if bad i || bad (i + 1) then 1 else 0

theorem touched_eq (bad : ℕ → Bool) (n : ℕ) :
    touched bad n = defects bad n + badRuns bad n := by
  rw [touched, defects, badRuns, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  cases bad i <;> cases bad (i+1) <;> rfl

theorem touched_le_length (bad : ℕ → Bool) (n : ℕ) : touched bad n ≤ n := by
  unfold touched
  calc
    _ ≤ ∑ _ ∈ Finset.range n, 1 := Finset.sum_le_sum (fun i _ => by split <;> omega)
    _ = _ := by simp

private theorem defect_shift (bad : ℕ → Bool) (n : ℕ) :
    (∑ i ∈ Finset.range n, if bad (i+1) then 1 else 0 : ℕ) +
      (if bad 0 then 1 else 0) = defects bad n + (if bad n then 1 else 0) := by
  unfold defects
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    omega

theorem touched_le_twice (bad : ℕ → Bool) (n : ℕ) (h₀ : bad 0 = false) (hn : bad n = false) :
    touched bad n ≤ 2 * defects bad n := by
  have he := defect_shift bad n
  simp only [h₀, hn, Bool.false_eq_true, ite_false, Nat.add_zero] at he
  have hle : badRuns bad n ≤ ∑ i ∈ Finset.range n, if bad (i+1) then 1 else 0 := by
    apply Finset.sum_le_sum
    intro i _
    cases bad i <;> cases bad (i+1) <;> decide
  rw [touched_eq]
  omega

theorem multiplier_product (bad : ℕ → Bool) (a τ : ℝ) (n : ℕ) :
    (∏ i ∈ Finset.range n, if bad i || bad (i+1) then τ else a) =
      a^(n-touched bad n) * τ^(touched bad n) := by
  induction n with
  | zero => simp [touched]
  | succ n ih =>
    have hlen := touched_le_length bad n
    rw [Finset.prod_range_succ, ih]
    have he : touched bad (n+1) = touched bad n + (if bad n || bad (n+1) then 1 else 0) := by
      simp only [touched, Finset.sum_range_succ]
    rw [he]
    cases h : bad n || bad (n+1)
    · simp only [Bool.false_eq_true, ite_false, Nat.add_zero]
      rw [show n+1-touched bad n = (n-touched bad n)+1 by omega, pow_succ]
      ring
    · simp only [ite_true]
      rw [Nat.add_sub_add_right, pow_succ]
      ring

variable {A S : Type*} [Fintype A] [Fintype S]
  {r : A → A → Prop} {E : Edges A S} {n : ℕ} {s t : S}

def CertifiedCut (r : A → A → Prop) (E : Edges A S) (n : ℕ) (s t : S) (i : ℕ) : Prop :=
  ∃ D : CliqueCover (cutGuard (E := E) (n := n) (s := s) (t := t) r i) (prefixCounts i),
    D.cost ≤ cutAlpha r E n s t i

theorem run_bound [Nonempty (AcceptedWord E n s t)] {H : Type*} [Fintype H]
    {τ : ℝ} (Rep : AlphabetRepresentation (H := H) r τ) (hτ : 0 < τ)
    (C : Code r E n s t) (hr : ∀ a, r a a)
    (bad : ℕ → Bool) (hgood : ∀ i ≤ n, bad i = false → CertifiedCut r E n s t i) :
    (Fintype.card (AcceptedWord E n s t) : ℝ) ≤
      (alphabetAlpha r)^(n - defects bad n - badRuns bad n) * τ^(defects bad n + badRuns bad n) := by
  let u₀ := Classical.choice (start_active_of_nonempty (E := E) (n := n) (s := s) (t := t))
  let un := Classical.choice (finish_active_of_nonempty (E := E) (n := n) (s := s) (t := t))
  rw [← (cut_finish C hr un).2, ← Nat.sub_add_eq, ← touched_eq, ← multiplier_product]
  apply telescope _ _ (cut_start C hr u₀).2
  · intro i _
    split
    · exact hτ.le
    · exact alpha_nonneg _ _
  · intro i hi
    by_cases hb : bad i || bad (i+1)
    · simpa [hb] using cut_theta_step Rep hτ hr C u₀ i
    · have hu : bad i = false := by cases hk : bad i <;> simp [hk] at hb ⊢
      have hv : bad (i+1) = false := by simpa [hu] using hb
      obtain ⟨D,hD⟩ := hgood i hi.le hu
      obtain ⟨D',hD'⟩ := hgood (i+1) (by omega) hv
      simpa [hb] using cut_perfect_step C hr u₀ i D D' hD hD'

#print axioms run_bound

end Width.GuardGrowth
