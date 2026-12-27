import GuardGrowth.Cover
import Width.GraphRun

open scoped Matrix BigOperators Classical

namespace Width.GuardGrowth

variable {A S : Type*} [Fintype A] [Fintype S]
  {r : A → A → Prop} {E : Edges A S} {n : ℕ} {s t : S}

noncomputable def cutAlpha (r : A → A → Prop) (E : Edges A S) (n : ℕ) (s t : S)
    (i : ℕ) : ℝ :=
  alpha (cutGuard (E := E) (n := n) (s := s) (t := t) r i) (prefixCounts i)

noncomputable def cutTheta (r : A → A → Prop) (E : Edges A S) (n : ℕ) (s t : S)
    (i : ℕ) : ℝ :=
  weightedTheta (cutGuard (E := E) (n := n) (s := s) (t := t) r i) (prefixCounts i)

theorem cut_legal (hr : ∀ a, r a a) (i : ℕ) :
    Legal (cutGuard (E := E) (n := n) (s := s) (t := t) r i)
      (cutGuard r (i+1)) r (cutOutgoing i) := by
  intro u v p q hp hq hdiff hconf hab
  have h₁ : E i u.val p.2 p.1.val := by simpa [cutOutgoing] using hp
  have h₂ : E i v.val q.2 q.1.val := by simpa [cutOutgoing] using hq
  refine guard_step hr u.property.1 (hconf.imp (congrArg Subtype.val) id) h₁ h₂ hab ?_
  intro he
  have huv : u = v := Subtype.ext (Prod.mk.inj he).1
  have hpq : p = q := Prod.ext (Subtype.ext (Prod.mk.inj (Prod.mk.inj he).2).2)
    (Prod.mk.inj (Prod.mk.inj he).2).1
  exact hdiff.elim (fun h => h huv) (fun h => h hpq)

theorem cut_alpha_step (hr : ∀ a, r a a) (u₀ : CutState E n s t 0) (i : ℕ)
    (C : CliqueCover (cutGuard r i) (prefixCounts (E := E) (n := n) (s := s) (t := t) i)) :
    cutAlpha r E n s t (i+1) ≤ alphabetAlpha r * C.cost := by
  unfold cutAlpha
  rw [← prefixCounts_step u₀ (Nat.le_succ i), ← cutOutgoing_weight]
  exact alpha_transfer_le_cover hr (cut_legal hr i) C

theorem cut_theta_step {H : Type*} [Fintype H] {τ : ℝ}
    (Rep : AlphabetRepresentation (H := H) r τ) (hτ : 0 < τ) (hr : ∀ a, r a a)
    (C : Code r E n s t) (u₀ : CutState E n s t 0) (i : ℕ) :
    cutTheta r E n s t (i+1) ≤ τ * cutTheta r E n s t i := by
  unfold cutTheta
  rw [← prefixCounts_step u₀ (Nat.le_succ i)]
  exact active_step_theta Rep hτ hr C i _ (fun v => (prefixCounts_pos v).le)

theorem cut_alpha_pos (C : Code r E n s t) (hr : ∀ a, r a a)
    [Nonempty (AcceptedWord E n s t)] {i : ℕ} (hi : i ≤ n) :
    0 < cutAlpha r E n s t i := by
  obtain ⟨v⟩ := cut_nonempty_of_accepted (E := E) (s := s) (t := t) hi
  have hv : Independent (cutGuard r i) {v} := by
    simpa [Independent] using fun h => cutGuard_irreflexive C hr i v v h rfl
  exact (prefixCounts_pos v).trans_le (by simpa [cutAlpha] using independent_le_alpha (prefixCounts i) hv)

private theorem singleton_values {V : Type*} [Fintype V] [Subsingleton V]
    (Q : V → V → Prop) (hq : ∀ u v, Q u v → u ≠ v)
    (w : V → ℝ) (v : V) (hw : ∀ u, 0 ≤ w u) :
    alpha Q w = w v ∧ weightedTheta Q w = w v := by
  have hdiag : ¬Q v v := fun h => hq v v h rfl
  have hsingle : Independent Q {v} := by simp [Independent, hdiag]
  have hlow : w v ≤ alpha Q w := by simpa using independent_le_alpha w hsingle
  have he : weightedTheta Q w = w v :=
    (ThetaGauge.W_of_nonneg Q (show 0 ≤ w from hw)).symm.trans (theta_of_singleton Q hq w v (hw v))
  have hal := alpha_le_theta hq w hw
  exact ⟨le_antisymm (hal.trans_eq he) hlow, he⟩

theorem cut_start (C : Code r E n s t) (hr : ∀ a, r a a) (u₀ : CutState E n s t 0) :
    cutAlpha r E n s t 0 = 1 ∧ cutTheta r E n s t 0 = 1 := by
  simpa only [cutAlpha, cutTheta, prefixCounts_start] using singleton_values
    (cutGuard r 0) (cutGuard_irreflexive C hr 0) (prefixCounts 0) u₀ (fun v => (prefixCounts_pos v).le)

theorem cut_finish (C : Code r E n s t) (hr : ∀ a, r a a) (un : CutState E n s t n) :
    cutAlpha r E n s t n = Fintype.card (AcceptedWord E n s t) ∧
      cutTheta r E n s t n = Fintype.card (AcceptedWord E n s t) := by
  let : Subsingleton (CutState E n s t n) := finish_subsingleton
  simpa only [cutAlpha, cutTheta, prefixCounts_finish C] using singleton_values
    (cutGuard r n) (cutGuard_irreflexive C hr n) (prefixCounts n) un (fun v => (prefixCounts_pos v).le)

theorem cut_perfect_step (C : Code r E n s t) (hr : ∀ a, r a a) (u₀ : CutState E n s t 0) (i : ℕ)
    (D : CliqueCover (cutGuard r i) (prefixCounts (E := E) (n := n) (s := s) (t := t) i))
    (D' : CliqueCover (cutGuard r (i+1)) (prefixCounts (E := E) (n := n) (s := s) (t := t) (i+1)))
    (hD : D.cost ≤ cutAlpha r E n s t i) (hD' : D'.cost ≤ cutAlpha r E n s t (i+1)) :
    cutTheta r E n s t (i+1) ≤ alphabetAlpha r * cutTheta r E n s t i := by
  have ht (j : ℕ) (F : CliqueCover (cutGuard r j)
      (prefixCounts (E := E) (n := n) (s := s) (t := t) j))
      (hF : F.cost ≤ cutAlpha r E n s t j) : cutTheta r E n s t j = cutAlpha r E n s t j :=
    theta_eq_alpha_of_cover (cutGuard_irreflexive C hr j) (fun v => (prefixCounts_pos v).le) F hF
  rw [ht _ D' hD', ht _ D hD]
  exact (cut_alpha_step hr u₀ i D).trans
    (mul_le_mul_of_nonneg_left hD (alpha_nonneg _ _))

theorem telescope {n : ℕ} (x v : ℕ → ℝ) (hx : x 0 = 1)
    (hv : ∀ i < n, 0 ≤ v i) (hs : ∀ i < n, x (i+1) ≤ v i * x i) :
    x n ≤ ∏ i ∈ Finset.range n, v i := by
  induction n with
  | zero => simp [hx]
  | succ n ih =>
    rw [Finset.prod_range_succ, mul_comm]
    exact (hs n (by omega)).trans (mul_le_mul_of_nonneg_left
      (ih (fun i hi => hv i (by omega)) (fun i hi => hs i (by omega))) (hv n (by omega)))

/-- Fractional comparison for actual accepted words, with a cover chosen
at each cut using its exact prefix multiplicities. -/
theorem fractional_product [Nonempty (AcceptedWord E n s t)]
    (C : Code r E n s t) (hr : ∀ a, r a a)
    (D : ∀ i, CliqueCover (cutGuard r i)
      (prefixCounts (E := E) (n := n) (s := s) (t := t) i)) :
    (Fintype.card (AcceptedWord E n s t) : ℝ) ≤ (alphabetAlpha r)^n *
      ∏ i ∈ Finset.range n, (D i).cost / cutAlpha r E n s t i := by
  let u₀ := Classical.choice (start_active_of_nonempty (E := E) (n := n) (s := s) (t := t))
  let un := Classical.choice (finish_active_of_nonempty (E := E) (n := n) (s := s) (t := t))
  have he : alphabetAlpha r ^ n = ∏ _ ∈ Finset.range n, alphabetAlpha r := by simp
  rw [← (cut_finish C hr un).1, he, ← Finset.prod_mul_distrib]
  apply telescope _ _ (cut_start C hr u₀).1
  · intro i hi
    exact mul_nonneg (alpha_nonneg _ _) (div_nonneg (D i).cost_nonneg
      (cut_alpha_pos C hr hi.le).le)
  · intro i hi
    rw [mul_assoc, div_mul_cancel₀ _ (cut_alpha_pos C hr hi.le).ne']
    exact cut_alpha_step hr u₀ i (D i)

end Width.GuardGrowth
