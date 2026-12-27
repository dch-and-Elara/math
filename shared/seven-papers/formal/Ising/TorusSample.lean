import Ising.PopulationMoment
import Ising.Planar

namespace Ising

open Finset Filter
open scoped BigOperators Topology
set_option maxHeartbeats 1350000

/-- Uniform k-subsets on a finite periodic square. The upper bound allows
any independent random mask with the same cap on single-site probabilities. -/
theorem critical_torus_uniform_sample (n : ℕ) [NeZero n] (hn : 2 ≤ n)
    (hd : DSS (criticalTorus n)) (hc : MonotoneBoundaryCoupling (criticalTorus n))
    (k : ℕ) (hk₀ : 0 < k) (hk : k ≤ Fintype.card (Torus n)) :
    let μ := zeroLaw (criticalTorus n)
    let q := uniformSizeMask k hk
    let N := (Fintype.card (Torus n):ℝ)
    let χ := rowSusceptibility (criticalTorus n) 0
    let a := (k:ℝ)/N*χ
    let D := ((N-k)/(N-1))*(1-χ/N)
    q.mean (fun U ↦ μ.mean (fun s ↦ (maskMagEstimate k U s-magnetization s)^2)) = N^2/k*D ∧
    a/(a+D) ≤ jointClue μ q magnetization ∧
    (∀ (q' : Law (Finset (Torus n))) (f : State (∅ : Finset (Torus n)) (fun _ ↦ false) → ℝ),
      (∀ x, reveal q' x ≤ (k:ℝ)/N) → jointClue μ q' f ≤ min 1 a) ∧
    jointClue μ q magnetization ≤ min 1 a := by
  let J := criticalTorus n
  let χ := rowSusceptibility J 0
  let N := (Fintype.card (Torus n):ℝ)
  let D := ((N-k)/(N-1))*(1-χ/N)
  have hN : 1 < Fintype.card (Torus n) := by
    simp only [Torus, Fintype.card_prod, ZMod.card]
    nlinarith
  have hN' : 0 < N := by unfold N; exact_mod_cast (show 0 < Fintype.card (Torus n) by omega)
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk₀
  have hconst (i : Torus n) : rowSusceptibility J i = χ := by
    simpa only [add_zero] using
      translate_row J (torusInteraction_invariant n criticalBeta criticalBeta_nonneg) i 0
  have hχ : 0 < χ := row_pos J hc 0
  have hv : variance (zeroLaw J) magnetization = N*χ := by
    rw [magnetization_variance_rows]
    change ∑ i, rowSusceptibility J i = _
    simp [hconst, sum_const, nsmul_eq_mul, N]
  have hup (q' : Law (Finset (Torus n))) (f : State (∅ : Finset (Torus n)) (fun _ ↦ false) → ℝ)
      (hm : ∀ x, reveal q' x ≤ (k:ℝ)/N) :
      jointClue (zeroLaw J) q' f ≤ min 1 ((k:ℝ)/N*χ) :=
    ising_susceptibility_clue J hd hc 0 q' f (by positivity) hm hχ.le (fun i ↦ (hconst i).le)
  refine ⟨?_, ?_, hup, hup _ _ (fun i ↦ (uniformSize_one k hk i).le)⟩
  · exact (uniformSize_transitive_mse J k hk₀ hk hN hconst).trans (mul_assoc _ _ _)
  · have hv' : 0 < variance (zeroLaw J) magnetization := hv.symm ▸ mul_pos hN' hχ
    have hl := uniformSize_transitive_clue_corrected J k hk₀ hk hN hv' hconst
    dsimp only at hl
    rw [hv, mul_assoc (N^2/k)] at hl
    apply le_trans _ hl
    change (k/N*χ)/(k/N*χ+D) ≤ (N*χ)/(N*χ+N^2/k*D)
    apply le_of_eq
    have hE : N*χ+N^2/k*D = (N^2/k)*(k/N*χ+D) := by
      rw [mul_add, show N^2/k*(k/N*χ) = N*χ by field_simp]
    rw [hE, div_mul_eq_div_div, show N*χ/(N^2/k) = k/N*χ by field_simp]

/-- Best expected clue among all independent experiments under a revealment
cap. Both the observable and the distribution of the mask can vary. -/
noncomputable def optimalClue {V : Type*} [Fintype V] [DecidableEq V]
    (μ : Law (State (∅ : Finset V) (fun _ ↦ false))) (δ : ℝ) : ℝ :=
  sSup {z : ℝ | ∃ (q : Law (Finset V)) (f : State (∅ : Finset V) (fun _ ↦ false) → ℝ),
    (∀ x, reveal q x ≤ δ) ∧ z = jointClue μ q f}

theorem critical_torus_optimal_clue (n : ℕ) [NeZero n] (hn : 2 ≤ n)
    (hd : DSS (criticalTorus n)) (hc : MonotoneBoundaryCoupling (criticalTorus n))
    (k : ℕ) (hk₀ : 0 < k) (hk : k ≤ Fintype.card (Torus n)) :
    let δ := (k:ℝ)/Fintype.card (Torus n)
    let a := δ*rowSusceptibility (criticalTorus n) 0
    1/(1+a) ≤ optimalClue (zeroLaw (criticalTorus n)) δ / a ∧
      optimalClue (zeroLaw (criticalTorus n)) δ / a ≤ 1 := by
  let μ := zeroLaw (criticalTorus n)
  let N := (Fintype.card (Torus n):ℝ)
  let χ := rowSusceptibility (criticalTorus n) 0
  let δ := (k:ℝ)/N
  let a := δ*χ
  let D := ((N-k)/(N-1))*(1-χ/N)
  let q := uniformSizeMask k hk
  have hN : 1 < N := by
    unfold N
    exact_mod_cast (show 1 < Fintype.card (Torus n) by
      simp only [Torus, Fintype.card_prod, ZMod.card]; nlinarith)
  have hNp := zero_lt_one.trans hN
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk₀
  have hχ : 0 < χ := row_pos _ hc 0
  have ha : 0 < a := mul_pos (div_pos hk' hNp) hχ
  obtain ⟨hmse, hlo, hup, _⟩ := critical_torus_uniform_sample n hn hd hc k hk₀ hk
  have hD : 0 ≤ D := by
    apply nonneg_of_mul_nonneg_right _ (div_pos (sq_pos_of_pos hNp) hk')
    rw [← hmse]
    exact q.mean_nonneg fun U ↦ μ.mean_nonneg fun s ↦ sq_nonneg _
  have hD1 : D ≤ 1 := by
    have hnk : (k:ℝ) ≤ N := by unfold N; exact_mod_cast hk
    have hkn : (1:ℝ) ≤ k := by exact_mod_cast hk₀
    have hfrac : (N-k)/(N-1) ≤ 1 :=
      (div_le_iff₀ (sub_pos.mpr hN)).mpr (by linarith)
    exact (mul_le_of_le_one_right (div_nonneg (sub_nonneg.mpr hnk) (by linarith))
      (sub_le_self _ (div_nonneg hχ.le hNp.le))).trans hfrac
  let Z := {z : ℝ | ∃ (q' : Law (Finset (Torus n))) (f : State (∅ : Finset (Torus n))
      (fun _ ↦ false) → ℝ), (∀ x, reveal q' x ≤ δ) ∧ z = jointClue μ q' f}
  have hmem : jointClue μ q magnetization ∈ Z :=
    ⟨q, magnetization, fun x ↦ (uniformSize_one k hk x).le, rfl⟩
  have hbound : ∀ z ∈ Z, z ≤ a := by
    rintro _ ⟨q', f, hq, rfl⟩
    exact (hup q' f hq).trans (min_le_right _ _)
  change 1/(1+a) ≤ sSup Z/a ∧ sSup Z/a ≤ 1
  constructor
  · apply (le_div_iff₀ ha).mpr
    apply le_trans _ (le_csSup (show BddAbove Z from ⟨a,hbound⟩) hmem)
    apply le_trans _ hlo
    rw [div_mul_eq_mul_div, one_mul]
    exact div_le_div_of_nonneg_left ha.le (add_pos_of_pos_of_nonneg ha hD) (by linarith)
  · exact (div_le_one ha).mpr (csSup_le ⟨_, hmem⟩ hbound)

theorem critical_torus_dilute_limit (n k : ℕ → ℕ) [∀ i, NeZero (n i)] (hn : ∀ i, 2 ≤ n i)
    (hd : ∀ i, DSS (criticalTorus (n i))) (hc : ∀ i, MonotoneBoundaryCoupling (criticalTorus (n i)))
    (hk₀ : ∀ i, 0 < k i) (hk : ∀ i, k i ≤ Fintype.card (Torus (n i))) :
    let δ := fun i ↦ (k i:ℝ)/Fintype.card (Torus (n i))
    let a := fun i ↦ δ i * rowSusceptibility (criticalTorus (n i)) 0
    Tendsto a atTop (𝓝 0) →
      Tendsto (fun i ↦ optimalClue (zeroLaw (criticalTorus (n i))) (δ i) / a i) atTop (𝓝 1) := by
  intro δ a ha
  have hl : Tendsto (fun i ↦ 1/(1+a i)) atTop (𝓝 1) := by
    simpa only [Pi.div_def, add_zero, div_one] using
      (tendsto_const_nhds (x := (1:ℝ))).div (ha.const_add 1) (by norm_num)
  have h i := critical_torus_optimal_clue (n i) (hn i) (hd i) (hc i) (k i) (hk₀ i) (hk i)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds
    (fun i ↦ (h i).1) (fun i ↦ (h i).2)

end Ising
