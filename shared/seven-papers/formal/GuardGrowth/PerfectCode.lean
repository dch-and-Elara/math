import GuardGrowth.Perfect

namespace Width.GuardGrowth

open scoped BigOperators Classical

universe u
variable {A : Type*} {S : Type u} [Fintype A] [Fintype S]
  {r : A → A → Prop} {E : Edges A S} {n : ℕ} {s t : S}

omit [Fintype A] [Fintype S] in
theorem cut_symmetric (hs : ∀ a b, r a b → r b a) (i : ℕ)
    (a b : CutState E n s t i) : cutGuard r i a b → cutGuard r i b a := by
  rintro ⟨p,q,hp,hq,hP,hQ,hne,hc⟩
  have hc' : List.Forall₂ (fun a b => r b a) (word p) (word q) :=
    hc.imp (fun a b h => hs a b h)
  exact ⟨q,p,hq,hp,hQ,hP,Ne.symm hne,hc'.flip⟩

def perfectCut (r : A → A → Prop) (E : Edges A S) (n : ℕ) (s t : S) (i : ℕ) : Prop :=
  Perfect (cutGuard (E := E) (n := n) (s := s) (t := t) r i)

theorem perfectCut_certified (WPG : WeightedPerfectTheorem.{u})
    (C : Code r E n s t) (hr : ∀ a, r a a) (hs : ∀ a b, r a b → r b a)
    (i : ℕ) (hp : perfectCut r E n s t i) : CertifiedCut r E n s t i := by
  obtain ⟨D,hD⟩ := perfect_cover WPG (cut_symmetric hs i)
    (fun v h => cutGuard_irreflexive C hr i v v h rfl) hp (fun v => block E 0 i v.val s)
  exact ⟨D, hD.le⟩

theorem perfect_run_bound (WPG : WeightedPerfectTheorem.{u}) [Nonempty (AcceptedWord E n s t)]
    {H : Type*} [Fintype H] {τ : ℝ} (Rep : AlphabetRepresentation (H := H) r τ)
    (hτ : 0 < τ) (C : Code r E n s t) (hr : ∀ a, r a a) (hs : ∀ a b, r a b → r b a) :
    let bad := fun i => decide (¬ perfectCut r E n s t i)
    (Fintype.card (AcceptedWord E n s t) : ℝ) ≤
      (alphabetAlpha r)^(n - defects bad n - badRuns bad n) * τ^(defects bad n + badRuns bad n) := by
  dsimp only
  apply run_bound Rep hτ C hr
  intro i _ hi
  have hp : perfectCut r E n s t i := by simpa using hi
  exact perfectCut_certified WPG C hr hs i hp

theorem width_four_upper (WPG : WeightedPerfectTheorem.{u}) (SPG : StrongPerfectTheorem.{u})
    [Nonempty (AcceptedWord E n s t)] (C : Code r E n s t) (hr : ∀ a, r a a)
    (hs : ∀ a b, r a b → r b a) (hw : ∀ i < n, Fintype.card (CutState E n s t i) ≤ 4) :
    (Fintype.card (AcceptedWord E n s t) : ℝ) ≤ alphabetAlpha r ^ n := by
  let u₀ := Classical.choice (start_active_of_nonempty (E := E) (n := n) (s := s) (t := t))
  let un := Classical.choice (finish_active_of_nonempty (E := E) (n := n) (s := s) (t := t))
  have hprod : alphabetAlpha r ^ n = ∏ _ ∈ Finset.range n, alphabetAlpha r := by simp
  rw [← (cut_finish C hr un).1, hprod]
  apply telescope (cutAlpha r E n s t) (fun _ => alphabetAlpha r)
    (cut_start C hr u₀).1 (fun _ _ => alpha_nonneg _ _)
  intro i hi
  have hp := perfect_of_card_le_four SPG (cut_symmetric hs i)
    (fun v h => cutGuard_irreflexive C hr i v v h rfl) (hw i hi)
  obtain ⟨D,hD⟩ := perfectCut_certified WPG C hr hs i hp
  exact (cut_alpha_step hr u₀ i D).trans (mul_le_mul_of_nonneg_left hD (alpha_nonneg _ _))

private theorem five_factor_product (bad : ℕ → Bool) (n : ℕ) :
    (∏ i ∈ Finset.range n, if bad i then (5/4 : ℝ) else 1) =
      (5/4 : ℝ)^defects bad n := by
  induction n with
  | zero => simp [defects]
  | succ n ih =>
    have he : defects bad (n + 1) = defects bad n + (if bad n then 1 else 0) := by
      simp only [defects, Finset.sum_range_succ]
    rw [Finset.prod_range_succ, ih, he, pow_add]
    cases bad n <;> simp

/-- Width-five upper bound with the exact vertex weights of each trellis cut. -/
theorem width_five_upper (WPG : WeightedPerfectTheorem.{u}) (SPG : StrongPerfectTheorem.{u})
    [Nonempty (AcceptedWord E n s t)] (C : Code r E n s t) (hr : ∀ a, r a a)
    (hs : ∀ a b, r a b → r b a) (hw : ∀ i < n, Fintype.card (CutState E n s t i) ≤ 5) :
    let bad := fun i => decide (¬ perfectCut r E n s t i)
    (Fintype.card (AcceptedWord E n s t) : ℝ) ≤ alphabetAlpha r ^ n * (5/4 : ℝ)^defects bad n := by
  let u₀ := Classical.choice (start_active_of_nonempty (E := E) (n := n) (s := s) (t := t))
  let un := Classical.choice (finish_active_of_nonempty (E := E) (n := n) (s := s) (t := t))
  dsimp only
  have ha : alphabetAlpha r ^ n = ∏ _ ∈ Finset.range n, alphabetAlpha r := by simp
  rw [← (cut_finish C hr un).1, ha, ← five_factor_product, ← Finset.prod_mul_distrib]
  apply telescope _ _ (cut_start C hr u₀).1
  · intro i hi
    exact mul_nonneg (alpha_nonneg _ _) (by split <;> norm_num)
  · intro i hi
    obtain ⟨D,hD⟩ := small_guard_cover WPG SPG (cut_symmetric hs i)
      (fun v h => cutGuard_irreflexive C hr i v v h rfl) (hw i hi) (fun v => block E 0 i v.val s)
    have he : (if decide (¬perfectCut r E n s t i) = true then (5/4 : ℝ) else 1) =
        (if Perfect (cutGuard (E := E) (n := n) (s := s) (t := t) r i) then 1 else 5/4) := by
      unfold perfectCut
      by_cases hp : Perfect (cutGuard (E := E) (n := n) (s := s) (t := t) r i) <;> simp [hp]
    rw [mul_assoc]
    exact (cut_alpha_step hr u₀ i D).trans
      (mul_le_mul_of_nonneg_left (by rw [he]; exact hD) (alpha_nonneg _ _))

#print axioms perfect_run_bound
#print axioms width_four_upper
#print axioms width_five_upper

end Width.GuardGrowth
