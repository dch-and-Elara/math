import Width.Result
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Filter
open scoped BigOperators Topology

namespace Width

/-- The average over all n+1 cuts, including the two endpoints.
    Lean's real logarithm assigns zero to a cut of width zero. -/
noncomputable def meanLogWidth (n : ℕ) (width : ℕ → ℕ) : ℝ :=
  (∑ i ∈ Finset.range (n + 1), Real.log (width i : ℝ)) / (n + 1 : ℝ)

/-- If every fixed positive width threshold captures a vanishing fraction
    of cuts, the mean logarithmic width tends to positive infinity. -/
theorem meanLogWidth_of_density_zero (n : ℕ → ℕ) (width : ℕ → ℕ → ℕ)
    (hDensity : ∀ W : ℕ, 1 ≤ W → Tendsto
      (fun j => (((Finset.range (n j + 1)).filter fun i => width j i ≤ W).card : ℝ) /
        (n j + 1 : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun j => meanLogWidth (n j) (width j)) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  let a : ℝ := max b 0
  have ha : 0 ≤ a := le_max_right b 0
  obtain ⟨m, hm⟩ := exists_nat_gt (Real.exp (2 * a))
  let W := m + 1
  have hW : 1 ≤ W := Nat.succ_le_succ (Nat.zero_le m)
  have hWpos : 0 < (W : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hW)
  have hlog : 2 * a ≤ Real.log (W : ℝ) := by
    apply (Real.le_log_iff_exp_le hWpos).mpr
    exact hm.le.trans (Nat.cast_le.mpr (Nat.le_succ m))
  filter_upwards [(hDensity W hW).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))]
    with j hj
  let cuts := Finset.range (n j + 1)
  let narrow := cuts.filter (fun i => width j i ≤ W)
  let wide := cuts.filter (fun i => ¬ width j i ≤ W)
  have hden : 0 < (n j + 1 : ℝ) := by positivity
  have hcards : (narrow.card : ℝ) + (wide.card : ℝ) = (n j + 1 : ℝ) := by
    have h : narrow.card + wide.card = cuts.card :=
      cuts.card_filter_add_card_filter_not (fun i => width j i ≤ W)
    rw [show cuts.card = n j + 1 from Finset.card_range (n j + 1)] at h
    exact_mod_cast h
  have hnarrow : (narrow.card : ℝ) < (1 / 2 : ℝ) * (n j + 1 : ℝ) :=
    (div_lt_iff₀ hden).mp hj
  have hwide : (n j + 1 : ℝ) / 2 ≤ wide.card := by
    linarith
  have hsum : (wide.card : ℝ) * (2 * a) ≤ ∑ i ∈ cuts, Real.log (width j i : ℝ) := by
    calc
      _ = ∑ _i ∈ wide, 2 * a := by simp [nsmul_eq_mul]
      _ ≤ ∑ i ∈ wide, Real.log (width j i : ℝ) := by
        apply Finset.sum_le_sum
        intro i hi
        have hiw : W ≤ width j i := le_of_lt (lt_of_not_ge (Finset.mem_filter.mp hi).2)
        exact hlog.trans (Real.log_le_log hWpos (Nat.cast_le.mpr hiw))
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun i _ _ => Real.log_natCast_nonneg (width j i))
  apply (le_div_iff₀ hden).mpr
  calc
    b * (n j + 1 : ℝ) ≤ a * (n j + 1 : ℝ) := mul_le_mul_of_nonneg_right (le_max_left b 0) hden.le
    _ = ((n j + 1 : ℝ) / 2) * (2 * a) := by ring
    _ ≤ (wide.card : ℝ) * (2 * a) := mul_le_mul_of_nonneg_right hwide (by positivity)
    _ ≤ _ := hsum

/-- Source 3163, Section 5(1). Along any sequence approaching the certified
    Lovász rate, the mean log of the active cut widths diverges. -/
theorem mean_log_width_diverges {A H : Type*} [Fintype A] [Fintype H]
    (ts : ThetaGauge.TarskiSeidenberg.{0}) {r : A → A → Prop} {τ : ℝ}
    (Rep : AlphabetRepresentation (H := H) r τ) (hr : ∀ a, r a a)
    (hτ : 0 < τ) (hc : ConjugateAbove τ)
    (S : ℕ → Type*) [∀ j, Fintype (S j)] (E : ∀ j, Edges A (S j))
    (n : ℕ → ℕ) (s t : ∀ j, S j) (C : ∀ j, Code r (E j) (n j) (s j) (t j))
    (hn : Tendsto n atTop atTop)
    (hRate : Tendsto (fun j => (Fintype.card (AcceptedWord (E j) (n j) (s j) (t j)) : ℝ)
      ^ ((n j : ℝ)⁻¹)) atTop (𝓝 τ)) :
    Tendsto (fun j => meanLogWidth (n j)
      (fun i => Fintype.card (CutState (E j) (n j) (s j) (t j) i))) atTop atTop := by
  apply meanLogWidth_of_density_zero
  intro W hW
  simpa only [narrowCuts] using narrow_cut_density_zero ts Rep hr hτ hc W hW S E n s t C hn hRate

#print axioms meanLogWidth_of_density_zero
#print axioms mean_log_width_diverges

end Width



