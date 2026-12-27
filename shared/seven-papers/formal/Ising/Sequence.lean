import Ising.Converse
import Ising.Susceptibility
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Find

namespace Ising

open Filter
open scoped Topology BigOperators

set_option maxHeartbeats 1800000

variable {V : ℕ → Type*} [∀ n, Fintype (V n)] [∀ n, DecidableEq (V n)]

abbrev ZeroState (W : Type*) [DecidableEq W] := State (∅ : Finset W) (fun _ ↦ false)

theorem clue_sequence_forces_divergence (J : ∀ n, Interaction (V n))
    (hd : ∀ n, DSS (J n)) (hc : ∀ n, MonotoneBoundaryCoupling (J n))
    (B : ∀ n, Finset (V n)) (η : ∀ n, Config (V n)) (g : ∀ n, V n → ℝ)
    (q : ∀ n, Law (Finset (V n))) (f : ∀ n, State (B n) (η n) → ℝ)
    (δ : ℕ → ℝ) (hn : ∀ n, 0 ≤ δ n) (hmax : ∀ n x, reveal (q n) x ≤ δ n)
    (hδ : Tendsto δ atTop (𝓝 0)) {e : ℝ} (he : 0 < e)
    (hclue : ∀ᶠ n in atTop, e ≤ jointClue (gibbs (J n) (g n) (B n) (η n)) (q n) (f n)) :
    Tendsto (fun n ↦ matrixNorm (correlationMatrix (J n))) atTop atTop := by
  apply tendsto_atTop.2
  intro c
  let d := max c 1
  have hd' : 0 < d := zero_lt_one.trans_le (le_max_right _ _)
  filter_upwards [hclue, hδ.eventually (gt_mem_nhds (div_pos he hd'))] with n hn' hsmall
  have hb := hn'.trans ((ising_delta_clue (J n) (hd n) (hc n) (g n) (q n) (f n)
    (hn n) (hmax n)).trans (min_le_right _ _))
  by_contra! hbad
  have hnd : matrixNorm (correlationMatrix (J n)) ≤ d := hbad.le.trans (le_max_left _ _)
  have hm := mul_le_mul_of_nonneg_left hnd (hn n)
  have hs : δ n * d < e := (lt_div_iff₀ hd').mp hsmall
  exact (not_lt_of_ge (hb.trans hm)) hs

/-- On the full zero-field sequence, diverging susceptibility norm gives one
sequence of Bernoulli masks and Boolean targets with full limiting clue.
Nondegeneracy is eventual and has a uniform quantitative lower bound. -/
theorem divergence_gives_boolean_sequence (J : ∀ n, Interaction (V n))
    (hc : ∀ n, MonotoneBoundaryCoupling (J n)) (hl : ∀ n, Lebowitz (J n))
    (hNorm : Tendsto (fun n ↦ matrixNorm (correlationMatrix (J n))) atTop atTop) :
    ∃ (p : ℕ → ℝ) (hp : ∀ n, 0 ≤ p n) (h1 : ∀ n, p n ≤ 1)
      (f : ∀ n, ZeroState (V n) → ℝ),
      Tendsto p atTop (𝓝 0) ∧ (∀ n s, f n s = 1 ∨ f n s = -1) ∧
      (∀ᶠ n in atTop, 87/256 ≤ variance (zeroLaw (J n)) (f n)) ∧
      Tendsto (fun n ↦ jointClue (zeroLaw (J n))
        (bernoulliMask (p n) (hp n) (h1 n)) (f n)) atTop (𝓝 1) := by
  classical
  let good (n k : ℕ) := (k + 1 : ℝ)^4 < matrixNorm (correlationMatrix (J n))
  let k (n : ℕ) := Nat.findGreatest (good n) n
  have hk : Tendsto k atTop atTop := by
    apply tendsto_atTop.2
    intro a
    filter_upwards [eventually_ge_atTop a, hNorm.eventually_gt_atTop ((a + 1 : ℝ)^4)]
      with n hn h
    exact Nat.le_findGreatest (P := good n) hn h
  have hgood : ∀ᶠ n in atTop, good n (k n) := by
    filter_upwards [hNorm.eventually_gt_atTop ((0 + 1 : ℝ)^4)] with n hn
    exact Nat.findGreatest_spec (P := good n) (Nat.zero_le n) hn
  let p (n : ℕ) := 1 / ((k n : ℝ) + 1)
  have hpos n : 0 < p n := by dsimp [p]; positivity
  have hp n := (hpos n).le
  have h1 n : p n ≤ 1 := by
    apply (div_le_iff₀ (show 0 < (k n : ℝ) + 1 by positivity)).mpr
    simpa using (Nat.cast_nonneg (α := ℝ) (k n))
  have hp0 : Tendsto p atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat.comp hk
  let q (n : ℕ) : Law (Finset (V n)) := bernoulliMask (p n) (hp n) (h1 n)
  have hf (n : ℕ) : ∃ f : ZeroState (V n) → ℝ,
      (∀ s, f s = 1 ∨ f s = -1) ∧
        (good n (k n) → 87/256 ≤ variance (zeroLaw (J n)) f ∧
          1 - 2000 * p n ≤ jointClue (zeroLaw (J n)) (q n) f) := by
    by_cases h : good n (k n)
    · let m := k n + 1
      let x : ℝ := (k n : ℝ) + 1
      have hx : 0 < x := by dsimp [x]; positivity
      have hx' : 1 ≤ x := by dsimp [x]; linarith [Nat.cast_nonneg (α := ℝ) (k n)]
      have hcast : (m : ℝ) = x := by simp [m, x]
      obtain ⟨f, hf, hvar, hlower⟩ := ising_boolean_converse (J n) (hc n) (hl n)
        (x^4) (pow_pos hx 4) h (p n) (hpos n) (h1 n) m (Nat.succ_pos _)
      refine ⟨f, hf, fun _ ↦ ⟨hvar, le_trans ?_ hlower⟩⟩
      apply sub_le_sub_left
      rw [hcast]
      change (1024/87 : ℝ) * (1 / x + 144 * x^2 * ((1 - 1/x)/(1/x)) / x^4) ≤ 2000 * (1/x)
      have hq : (1 - 1/x) / (1/x) = x - 1 := by field_simp
      rw [hq]
      have hpart : 144 * x^2 * (x-1) / x^4 ≤ 144 / x := by
        calc
          _ ≤ 144 * x^2 * x / x^4 := by gcongr; linarith
          _ = _ := by field_simp
      have hsmall : (1024/87 : ℝ) * (1 / x + 144 / x) ≤ 2000 * (1/x) := by
        rw [← add_div]
        calc
          _ = ((1024/87 : ℝ) * (1 + 144)) / x := by ring
          _ ≤ 2000 / x := div_le_div_of_nonneg_right (by norm_num) hx.le
          _ = _ := by ring
      exact (mul_le_mul_of_nonneg_left (add_le_add_right hpart (1/x))
        (by norm_num : 0 ≤ (1024/87 : ℝ))).trans hsmall
    · exact ⟨fun _ ↦ 1, fun _ ↦ Or.inl rfl, fun hg ↦ (h hg).elim⟩
  choose f hF using hf
  have hlow : ∀ᶠ n in atTop, 1 - 2000 * p n ≤ jointClue (zeroLaw (J n)) (q n) (f n) :=
    hgood.mono fun n hn ↦ ((hF n).2 hn).2
  refine ⟨p, hp, h1, f, hp0, fun n ↦ (hF n).1, hgood.mono (fun n hn ↦ ((hF n).2 hn).1), ?_⟩
  have hLimit : Tendsto (fun n ↦ 1 - 2000 * p n) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := (2000 : ℝ))).mul hp0)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hLimit tendsto_const_nhds hlow
    (Eventually.of_forall fun n ↦ jointClue_le_one (zeroLaw (J n)) (gibbs_pos (J n) 0 ∅ _)
      (q n) (f n))

end Ising
