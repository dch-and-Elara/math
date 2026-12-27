import Network.SelfInformation
import Mathlib.MeasureTheory.Measure.Real

namespace Network

open Finset MeasureTheory

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq B]

omit [Fintype B] in
theorem conditional_word_log (p : A → ℝ) (f : A → B) (hp : ∀ a, 0 ≤ p a)
    {d : ℕ} {x : Fin d → A} (hx : 0 < wordMass p x) :
    Real.log (wordMass (childProb p f) x) = - ∑ k, childInfo p f (x k) := by
  have hn (k : Fin d) (_ : k ∈ univ) : childProb p f (x k) ≠ 0 := by
    intro h
    have he := childProb_mass p f hp (x k)
    rw [h, mul_zero] at he
    exact hx.ne' (prod_eq_zero (mem_univ k) he.symm)
  exact (Real.log_prod hn).trans (by simp [childInfo])

omit [Fintype B] in
theorem conditional_word_sum (p : A → ℝ) (f : A → B) (hp : ∀ a, 0 ≤ p a)
    {d : ℕ} (y : Fin d → B) (S : Finset (Fin d → A))
    (hS : ∀ x ∈ S, f ∘ x = y) :
    ∑ x ∈ S, wordMass (childProb p f) x ≤ 1 := by
  let q (k : Fin d) (a : A) := if f a = y k then childProb p f a else 0
  have hq (k : Fin d) (a : A) : 0 ≤ q k a := by
    unfold q
    split
    · exact (childProb_bounds p f hp a).1
    · exact le_rfl
  have hsum (k : Fin d) : ∑ a, q k a ≤ 1 := by
    simp only [q, ← sum_filter]
    change ∑ a ∈ fiberFinset f (y k), childProb p f a ≤ 1
    calc
      _ = ∑ a ∈ fiberFinset f (y k), p a / marginalMass p f (y k) :=
        sum_congr rfl fun a ha => by rw [childProb, (mem_fiberFinset f _ _).mp ha]
      _ ≤ _ := by
        rw [← sum_div]
        change marginalMass p f (y k) / marginalMass p f (y k) ≤ 1
        by_cases h : marginalMass p f (y k) = 0
        · simp [h]
        · exact (div_self h).le
  calc
    _ = ∑ x ∈ S, ∏ k, q k (x k) := by
      apply sum_congr rfl
      intro x hx
      exact prod_congr rfl fun k _ => (ite_eq_left (congrFun (hS x hx) k : f (x k) = y k)).symm
    _ ≤ ∑ x : Fin d → A, ∏ k, q k (x k) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => prod_nonneg fun k _ => hq k _
    _ ≤ 1 := by
      rw [← Fintype.prod_sum q]
      exact prod_le_one₀ (fun k _ => sum_nonneg fun a _ => hq k a) (fun k _ => hsum k)

omit [Fintype B] in
theorem typical_fiber_card (p : A → ℝ) (f : A → B) (hp : ∀ a, 0 ≤ p a)
    {d : ℕ} (y : Fin d → B) (S : Finset (Fin d → A))
    (hS : ∀ x ∈ S, f ∘ x = y) {r : ℝ} (ht : ∀ x ∈ S, TypicalChild p f r x) :
    (S.card : ℝ) ≤ Real.exp (d * r) := by
  have h : (S.card : ℝ) * Real.exp (-(d * r)) ≤ 1 := by
    rw [← nsmul_eq_mul, ← sum_const]
    apply le_trans _ (conditional_word_sum p f hp y S hS)
    apply sum_le_sum
    intro x hx
    have hlog := conditional_word_log p f hp (ht x hx).1
    have hpos : 0 < wordMass (childProb p f) x := by
      apply prod_pos
      intro k _
      apply lt_of_le_of_ne (childProb_bounds p f hp _).1
      intro hz
      have he := childProb_mass p f hp (x k)
      rw [← hz, mul_zero] at he
      exact (ht x hx).1.ne' (prod_eq_zero (mem_univ k) he.symm)
    rw [← Real.le_log_iff_exp_le hpos, hlog]
    exact neg_le_neg (ht x hx).2
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)] at h
  exact h

omit [Fintype B] in
/-- One code table indexed only by the fine word. For a fixed parent word
    its restriction to typical children is injective. -/
theorem pack_typical_fibers (p : A → ℝ) (f : A → B) (hp : ∀ a, 0 ≤ p a)
    {d t : ℕ} {r : ℝ} (hbudget : Real.exp (d*r) ≤ (2 : ℝ)^t) :
    ∃ e : (Fin d → A) → Digits 2 t, ∀ x y, TypicalChild p f r x →
      TypicalChild p f r y → f ∘ x = f ∘ y → e x = e y → x = y := by
  classical
  let S (y : Fin d → B) := univ.filter fun x : Fin d → A => f ∘ x = y ∧ TypicalChild p f r x
  have hc (y : Fin d → B) : Nonempty (↥(S y) ↪ Digits 2 t) := by
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_coe, digits_card]
    have hh := typical_fiber_card p f hp y (S y) (fun x hx => (mem_filter.mp hx).2.1)
      (r := r) (fun x hx => (mem_filter.mp hx).2.2)
    exact_mod_cast hh.trans hbudget
  let E (y : Fin d → B) := (hc y).some
  let e (x : Fin d → A) : Digits 2 t :=
    if h : x ∈ S (f ∘ x) then E _ ⟨x,h⟩ else 0
  have he (x : Fin d → A) (hx : TypicalChild p f r x) (y : Fin d → B) (hxy : f ∘ x = y) :
      e x = E y ⟨x,mem_filter.mpr ⟨mem_univ _, hxy, hx⟩⟩ := by
    subst y
    exact dite_eq_left (mem_filter.mpr ⟨mem_univ _, rfl, hx⟩)
  refine ⟨e, fun x y hx hy hxy h => ?_⟩
  rw [he x hx _ hxy, he y hy _ rfl] at h
  exact congrArg Subtype.val ((E _).injective h)

section Scalar

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {a d : ℕ}

def wordLabel (L : ℝ → Fin a) (x : Block d) : Fin d → Fin a := fun k => L (x k)

theorem measurable_wordLabel {L : ℝ → Fin a} (hL : Measurable L) :
    Measurable (wordLabel (d := d) L) :=
  Measurable.of_eval fun k => hL.comp (measurable_pi_apply k)

theorem wordLabel_preimage (μ : Measure ℝ) [IsProbabilityMeasure μ] {L : ℝ → Fin a}
    (hL : Measurable L) (S : Finset (Fin d → Fin a)) :
    (Measure.pi (fun _ : Fin d => μ)).real (wordLabel L ⁻¹' (↑S : Set (Fin d → Fin a))) =
      ∑ x ∈ S, wordMass (atomMass μ L) x := by
  rw [← sum_measureReal_preimage_singleton S (fun x _ =>
    measurable_wordLabel hL (measurableSet_singleton x))]
  apply sum_congr rfl
  intro x _
  have he : wordLabel L ⁻¹' {x} = Set.pi Set.univ (fun k => L ⁻¹' {x k}) := by
    ext z
    simp [Set.mem_pi, wordLabel, funext_iff]
  rw [he, measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
  rfl

/-- Probability is taken under the actual spatial product of the raw scalar law. -/
theorem atypical_bound {b M : ℕ} {L : ℝ → Fin a} (hL : Measurable L)
    (f : Fin a → Fin b) (hc : ∀ j, (fiberFinset f j).card ≤ M)
    {δ r : ℝ} (hδ : 0 < δ) (hd : 0 < d)
    (hr : shannon (atomMass μ L) - shannon (marginalMass (atomMass μ L) f) + δ ≤ r) :
    (Measure.pi (fun _ : Fin d => μ)).real
      {x | ¬ TypicalChild (atomMass μ L) f r (wordLabel L x)} ≤ 4 * M / (d * δ^2) := by
  classical
  let p := atomMass μ L
  let bad := univ.filter fun w : Fin d → Fin a => ¬ TypicalChild p f r w
  have he : {x : Block d | ¬ TypicalChild p f r (wordLabel L x)} =
      wordLabel L ⁻¹' (↑bad : Set (Fin d → Fin a)) := by ext; simp [bad]
  rw [he, wordLabel_preimage μ hL]
  apply childInfo_tail p f (atomMass_nonneg _ _) (atomMass_sum μ hL) hc hd hδ rfl
  intro x hx hpos
  have hlt : d * r < ∑ k, childInfo p f (x k) :=
    lt_of_not_ge fun hh => (mem_filter.mp hx).2 ⟨hpos,hh⟩
  apply le_trans _ (le_abs_self _)
  have hu := mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg d)
  dsimp [p] at *
  linarith

end Scalar

#print axioms Network.typical_fiber_card
#print axioms Network.pack_typical_fibers
#print axioms Network.atypical_bound

end Network
