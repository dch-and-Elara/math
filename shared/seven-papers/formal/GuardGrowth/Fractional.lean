import GuardGrowth.PerfectCode

namespace Width.GuardGrowth

open scoped Classical BigOperators

variable {V : Type*} [Fintype V] {Q : V → V → Prop} {w : V → ℝ}

noncomputable def kappa (Q : V → V → Prop) (w : V → ℝ) :=
  sInf (Set.range (CliqueCover.cost (Q := Q) (w := w)))

theorem kappa_le (C : CliqueCover Q w) : kappa Q w ≤ C.cost :=
  csInf_le ⟨0,by rintro _ ⟨D,rfl⟩; exact D.cost_nonneg⟩ (Set.mem_range_self C)

theorem le_kappa (hw : ∀ i, 0 ≤ w i) {b : ℝ} (h : ∀ C : CliqueCover Q w, b ≤ C.cost) :
    b ≤ kappa Q w := by
  let C : CliqueCover Q w := CliqueCover.ofIndexed (fun v : V => {v}) w hw
    (by intro v; simp [Clique]) (fun v => by simp)
  apply le_csInf (s := Set.range (CliqueCover.cost (Q := Q) (w := w))) ⟨C.cost,C,rfl⟩
  rintro _ ⟨D,rfl⟩
  exact h D

theorem alpha_le_kappa (hq : ∀ u v, Q u v → u ≠ v) (hw : ∀ i, 0 ≤ w i) :
    alpha Q w ≤ kappa Q w :=
  le_kappa hw (fun D => (alpha_le_theta hq w hw).trans (theta_le_cover hq D))

theorem cycleFive_kappa (w : Fin 5 → ℝ) (hw : ∀ i, 0 ≤ w i) :
    kappa cycleFive w = max (alpha cycleFive w) ((∑ j, w j) / 2) := by
  obtain ⟨⟨C,he⟩,hl⟩ := cycleFive_fractional_exact w hw
  exact le_antisymm ((kappa_le C).trans_eq he) (le_kappa hw hl)

variable {A S : Type*} [Fintype A] [Fintype S]
  {r : A → A → Prop} {E : Edges A S} {n : ℕ} {s t : S}

noncomputable def cutKappa (r : A → A → Prop) (E : Edges A S) (n : ℕ) (s t : S)
    (i : ℕ) : ℝ := kappa (cutGuard (E := E) (n := n) (s := s) (t := t) r i) (prefixCounts i)

theorem cut_kappa_step (hr : ∀ a, r a a) (u₀ : CutState E n s t 0) (i : ℕ) :
    cutAlpha r E n s t (i+1) ≤ alphabetAlpha r * cutKappa r E n s t i := by
  have hpos (u : CutState E n s t i) := (prefixCounts_pos u).le
  have hα : 0 ≤ alphabetAlpha r := alpha_nonneg _ _
  rcases hα.eq_or_lt with h | h
  · let C : CliqueCover (cutGuard r i) (prefixCounts (E := E) (n := n) (s := s) (t := t) i) :=
      CliqueCover.ofIndexed (fun v => {v}) _ hpos (by intro v; simp [Clique]) (fun v => by simp)
    simpa only [← h,zero_mul] using cut_alpha_step hr u₀ i C
  · apply (div_le_iff₀' h).mp
    exact le_kappa hpos (fun D => (div_le_iff₀' h).mpr (cut_alpha_step hr u₀ i D))

/-- Equation (4) with the infimum itself, without needing a choice of optimizers. -/
theorem fractional_optimum [Nonempty (AcceptedWord E n s t)]
    (C : Code r E n s t) (hr : ∀ a, r a a) :
    (Fintype.card (AcceptedWord E n s t) : ℝ) ≤ (alphabetAlpha r)^n *
      ∏ i ∈ Finset.range n, cutKappa r E n s t i / cutAlpha r E n s t i := by
  let u₀ := Classical.choice (start_active_of_nonempty (E := E) (n := n) (s := s) (t := t))
  let un := Classical.choice (finish_active_of_nonempty (E := E) (n := n) (s := s) (t := t))
  have he : alphabetAlpha r ^ n = ∏ _ ∈ Finset.range n, alphabetAlpha r := by simp
  rw [← (cut_finish C hr un).1, he, ← Finset.prod_mul_distrib]
  apply telescope _ _ (cut_start C hr u₀).1
  · intro i hi
    have hk : 0 ≤ cutKappa r E n s t i :=
      le_kappa (fun v => (prefixCounts_pos v).le) (fun D => D.cost_nonneg)
    exact mul_nonneg (alpha_nonneg _ _) (div_nonneg hk (cut_alpha_pos C hr hi.le).le)
  · intro i hi
    rw [mul_assoc, div_mul_cancel₀ _ (cut_alpha_pos C hr hi.le).ne']
    exact cut_kappa_step hr u₀ i

#print axioms cycleFive_kappa
#print axioms fractional_optimum

end Width.GuardGrowth