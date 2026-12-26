import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace Journal.SignalGrid

open MeasureTheory Set
open scoped BigOperators Function

/-- The periodic gap with normalized endpoints a and a + δ in each period. -/
noncomputable def gap {X : Type*} (f : X → ℝ) (a δ : ℝ) : Set X :=
  (fun x => Int.fract (f x)) ⁻¹' Ico a (a + δ)

theorem gap_measurable {X : Type*} [MeasurableSpace X] {f : X → ℝ}
    (hf : Measurable f) (a δ : ℝ) : MeasurableSet (gap f a δ) :=
  measurableSet_Ico.preimage hf.fract

/-- A finite collection of evenly spaced shifts gives pairwise disjoint
periodic gaps. Some shift therefore loses at most twice the normalized gap width
times the total mass, for an arbitrary finite measure. -/
theorem exists_small_gap {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] {f : X → ℝ} (hf : Measurable f)
    {δ : ℝ} (hδ : 0 ≤ δ) (hδ' : δ ≤ 1 / 2) :
    ∃ a : ℝ, 0 ≤ a ∧ a + δ ≤ 1 ∧ μ.real (gap f a δ) ≤ 2 * δ * μ.real univ := by
  rcases hδ.eq_or_lt with hzero | hpos
  · subst δ
    exact ⟨0, le_rfl, by norm_num, by simp [gap]⟩
  let n := ⌊1 / δ⌋₊
  have hn_lt : 1 / δ < (n : ℝ) + 1 := Nat.lt_floor_add_one _
  have hn_le : (n : ℝ) ≤ 1 / δ := Nat.floor_le (div_nonneg zero_le_one hδ)
  have hprod := (div_lt_iff₀ hpos).1 hn_lt
  have hn : 0 < (n : ℝ) := by
    have hnonneg : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    by_contra! h
    have hzero : (n : ℝ) = 0 := le_antisymm h hnonneg
    rw [hzero, zero_add, one_mul] at hprod
    linarith
  have hn_nat : 0 < n := by exact_mod_cast hn
  let : Nonempty (Fin n) := ⟨⟨0, hn_nat⟩⟩
  have hwidth : δ ≤ 1 / (n : ℝ) := by
    apply (le_div_iff₀ hn).2
    simpa only [mul_comm δ] using (le_div_iff₀ hpos).1 hn_le
  have hfrac : 1 / (n : ℝ) ≤ 2 * δ := by
    apply (div_le_iff₀ hn).2
    nlinarith only [hprod, hδ']
  let a (j : Fin n) : ℝ := (j.val : ℝ) / (n : ℝ)
  have ha (j : Fin n) : 0 ≤ a j := div_nonneg (Nat.cast_nonneg _) hn.le
  have ha' (j : Fin n) : a j + δ ≤ 1 := by
    have hj : (j.val : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast j.isLt
    calc
      a j + δ ≤ a j + 1 / (n : ℝ) := add_le_add_right hwidth _
      _ = ((j.val : ℝ) + 1) / (n : ℝ) := (add_div ..).symm
      _ ≤ 1 := (div_le_one₀ hn).2 hj
  have hdisj (i j : Fin n) (hij : i < j) : Disjoint (gap f (a i) δ) (gap f (a j) δ) := by
    have hij' : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hij)
    have hab : a i + δ ≤ a j := calc
      _ ≤ a i + 1 / (n : ℝ) := add_le_add_right hwidth _
      _ = ((i.val : ℝ) + 1) / (n : ℝ) := (add_div ..).symm
      _ ≤ a j := div_le_div_of_nonneg_right hij' hn.le
    refine Set.disjoint_left.2 fun x hxi hxj => ?_
    exact (not_lt_of_ge (hab.trans hxj.1)) hxi.2
  have hpair : Pairwise (Disjoint on (fun j => gap f (a j) δ)) := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact hdisj i j h
    · exact (hdisj j i h).symm
  have hsum : (∑ j, μ.real (gap f (a j) δ)) ≤ μ.real univ := by
    rw [← measureReal_iUnion_fintype hpair (fun j => gap_measurable hf (a j) δ)]
    exact measureReal_mono (subset_univ _)
  have havg : ∃ j, μ.real (gap f (a j) δ) ≤ μ.real univ / (n : ℝ) := by
    by_contra! h
    have hlt : (∑ _j : Fin n, μ.real univ / (n : ℝ)) <
        ∑ j, μ.real (gap f (a j) δ) :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun j _ => h j)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_div_cancel₀ _ hn.ne'] at hlt
    exact hlt.not_ge hsum
  obtain ⟨j, hj⟩ := havg
  refine ⟨a j, ha j, ha' j, hj.trans ?_⟩
  rw [div_eq_mul_inv, mul_comm (μ.real univ), ← one_div]
  exact mul_le_mul_of_nonneg_right hfrac measureReal_nonneg

/-- Outside a periodic gap, the elementary floor index gives the retained
half-open interval. The upper bound on the shift keeps each gap in a period. -/
theorem mem_retained_interval {u a δ : ℝ}
    (ha : 0 ≤ a) (ha' : a + δ ≤ 1) (hu : Int.fract u ∉ Ico a (a + δ)) :
    u ∈ Ico (a + (⌊u - a⌋ : ℤ) + δ) (a + (⌊u - a⌋ : ℤ) + 1) := by
  let k := ⌊u - a⌋
  have hk : (k : ℝ) ≤ u - a := Int.floor_le _
  have hk' : u - a < (k : ℝ) + 1 := Int.lt_floor_add_one _
  change a + (k : ℝ) + δ ≤ u ∧ u < a + (k : ℝ) + 1
  refine ⟨?_, by linarith⟩
  by_contra! h
  have hfloor : ⌊u⌋ = k := Int.floor_eq_iff.2 ⟨by linarith, by linarith⟩
  apply hu
  change a ≤ u - (⌊u⌋ : ℤ) ∧ u - (⌊u⌋ : ℤ) < a + δ
  rw [hfloor]
  exact ⟨by linarith, by linarith⟩

#print axioms exists_small_gap
#print axioms mem_retained_interval

end Journal.SignalGrid
