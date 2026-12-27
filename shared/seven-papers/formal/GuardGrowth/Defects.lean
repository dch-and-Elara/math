import GuardGrowth.Small

namespace Width.GuardGrowth

open Filter
open scoped Classical Topology

universe u
variable {A H : Type*} [Fintype A] [Fintype H] {r : A → A → Prop} {τ : ℝ}

noncomputable def badCut {S : Type*} [Fintype S] (r : A → A → Prop) (E : Edges A S)
    (n : ℕ) (s t : S) (i : ℕ) : Bool := decide (¬perfectCut r E n s t i)

private theorem perfect_subsingleton {V : Type*} [Subsingleton V] (Q : V → V → Prop)
    (hi : ∀ v, ¬Q v v) : Perfect Q := by
  intro I
  refine ⟨I,Finset.Subset.refl _,fun a _ b _ h => (h (Subsingleton.elim _ _)).elim,
    fun a => (Fintype.equivFinOfCardEq (Fintype.card_coe I)) a,?_⟩
  intro a b hab
  have he : a.val = b.val := Subsingleton.elim _ _
  exact (hi _ (he ▸ hab)).elim

theorem normalized_bound {a x τ : ℝ} (ha : 0 < a) (hat : a ≤ τ) (bad : ℕ → Bool)
    {n : ℕ} (h₀ : bad 0 = false) (hn : bad n = false)
    (hx : x ≤ a^(n-defects bad n-badRuns bad n) * τ^(defects bad n + badRuns bad n)) :
    x ≤ a^n * (τ/a)^min (2 * defects bad n) n := by
  rw [← Nat.sub_add_eq,← touched_eq] at hx
  have hl := touched_le_length bad n
  have hh := touched_le_twice bad n h₀ hn
  apply hx.trans
  calc
    _ = a^n * (τ/a)^touched bad n := by
      rw [div_pow,← mul_div_assoc,eq_div_iff (pow_ne_zero _ ha.ne'),mul_right_comm,← pow_add,Nat.sub_add_cancel hl]
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ((one_le_div ha).mpr hat)
      (le_min hh hl)) (pow_nonneg ha.le _)

theorem perfect_defect_bound (WPG : WeightedPerfectTheorem.{u})
    {S : Type u} [Fintype S] {E : Edges A S} {n : ℕ} {s t : S}
    [Nonempty (AcceptedWord E n s t)] (a : A) (Rep : AlphabetRepresentation (H := H) r τ)
    (hτ : 0 < τ) (C : Code r E n s t) (hr : ∀ a, r a a) (hs : ∀ a b, r a b → r b a) :
    (Fintype.card (AcceptedWord E n s t) : ℝ) ≤
      alphabetAlpha r ^ n * (τ/alphabetAlpha r)^min (2 * defects (badCut r E n s t) n) n := by
  have h₀ : perfectCut r E n s t 0 := perfect_subsingleton _
    (fun v h => cutGuard_irreflexive C hr 0 v v h rfl)
  have : Subsingleton (CutState E n s t n) := finish_subsingleton
  have hn : perfectCut r E n s t n := perfect_subsingleton _
    (fun v h => cutGuard_irreflexive C hr n v v h rfl)
  exact normalized_bound (zero_lt_one.trans_le (alphabetAlpha_ge_one a r)) (alphabetAlpha_le Rep hτ)
    _ (by simp [badCut,h₀]) (by simp [badCut,hn]) (perfect_run_bound WPG Rep hτ C hr hs)

theorem log_defect_lower {a x : ℝ} {n h : ℕ} (ha : 0 < a) (hat : a < τ)
    (hn : 0 < n) (hx : 0 < x) (hb : x ≤ a^n * (τ/a)^min (2*h) n) :
    Real.log (x ^ (n : ℝ)⁻¹ / a) / (2 * Real.log (τ/a)) ≤ (h : ℝ) / n := by
  have hlt := (one_lt_div ha).mpr hat
  have hl := Real.log_pos hlt
  have hp := Real.log_le_log hx (hb.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hlt.le (min_le_left _ _)) (pow_nonneg ha.le n)))
  rw [Real.log_mul (pow_pos ha _).ne' (pow_pos (zero_lt_one.trans hlt) _).ne',
    Real.log_pow, Real.log_pow,Nat.cast_mul,Nat.cast_ofNat] at hp
  rw [Real.log_div (Real.rpow_pos_of_pos hx _).ne' ha.ne',Real.log_rpow hx,
    div_le_div_iff₀ (by positivity) (by positivity)]
  have hn' : (n : ℝ) ≠ 0 := by positivity
  rw [sub_mul,mul_assoc, mul_comm (Real.log x),← mul_assoc,inv_mul_cancel₀ hn',one_mul]
  linarith

/-- Corollary A2, for any sequence of specified realizations. -/
theorem defect_liminf (WPG : WeightedPerfectTheorem.{u}) (a : A)
    (Rep : AlphabetRepresentation (H := H) r τ) (hr : ∀ a, r a a)
    (hs : ∀ a b, r a b → r b a) (hat : alphabetAlpha r < τ)
    {S : ℕ → Type u} [∀ j, Fintype (S j)] (E : ∀ j, Edges A (S j))
    (n : ℕ → ℕ) (s t : ∀ j, S j) (C : ∀ j, Code r (E j) (n j) (s j) (t j))
    [∀ j, Nonempty (AcceptedWord (E j) (n j) (s j) (t j))]
    (hn : Tendsto n atTop atTop) {R : ℝ} (hR : alphabetAlpha r < R)
    (ht : Tendsto (fun j => (Fintype.card (AcceptedWord (E j) (n j) (s j) (t j)) : ℝ) ^
        (n j : ℝ)⁻¹) atTop (𝓝 R)) :
    Real.log (R / alphabetAlpha r) / (2 * Real.log (τ / alphabetAlpha r)) ≤
      liminf (fun j => (defects (badCut r (E j) (n j) (s j) (t j)) (n j) : ℝ) / n j) atTop := by
  have ha := zero_lt_one.trans_le (alphabetAlpha_ge_one a r)
  have hp := div_pos (ha.trans hR) ha
  have hl := ((ht.div_const (alphabetAlpha r)).log hp.ne').div_const (2 * Real.log (τ/alphabetAlpha r))
  rw [← hl.liminf_eq]
  apply liminf_le_liminf
  · filter_upwards [hn.eventually (eventually_gt_atTop 0)] with j hj
    exact log_defect_lower ha hat hj (by exact_mod_cast Fintype.card_pos)
      (perfect_defect_bound WPG a Rep (ha.trans hat) (C j) hr hs)
  · exact hl.isBoundedUnder_ge
  · apply isCoboundedUnder_ge_of_eventually_le _ (x := (1 : ℝ))
    filter_upwards [hn.eventually (eventually_gt_atTop 0)] with j hj
    apply (div_le_one (by exact_mod_cast hj : (0 : ℝ) < n j)).mpr
    have h := touched_le_length (badCut r (E j) (n j) (s j) (t j)) (n j)
    rw [touched_eq] at h
    exact_mod_cast (Nat.le_add_right _ _).trans h

#print axioms perfect_defect_bound
#print axioms defect_liminf

end Width.GuardGrowth