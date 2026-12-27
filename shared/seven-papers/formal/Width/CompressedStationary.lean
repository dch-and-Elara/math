import Width.Empirical
import Width.Labels
import Width.Density
import Width.Stationary
import Mathlib.Tactic.Linarith

open Set Filter MeasureTheory
open scoped ENNReal Topology BigOperators BoundedContinuousFunction

namespace Width

def shiftPath {Y : Type*} (t : ℤ) (p : ℤ → Y) : ℤ → Y := fun j => p (j+t)

theorem continuous_shiftPath {Y : Type*} [TopologicalSpace Y] (t : ℤ) :
    Continuous (shiftPath (Y := Y) t) :=
  continuous_pi (fun i => continuous_apply (i+t))

/-- Padding outside the window cannot create long labels. Inside the window,
    a translated position counts each genuine gap at most once. -/
theorem shifted_tail_count (len : ℤ → ℕ) (k L : ℕ) (t : ℤ)
    (hfill : ∀ i, ¬ (0 ≤ i ∧ i < (k : ℤ)) → len i ≤ L) :
    (L+1) * ((Finset.range k).filter (fun j : ℕ => L < len ((j : ℤ)+t))).card ≤
      ∑ j ∈ Finset.range k, len (j : ℤ) := by
  let s := (Finset.range k).filter (fun j : ℕ => L < len ((j : ℤ)+t))
  let f : ℕ → ℕ := fun j => ((j : ℤ)+t).toNat
  have hin j (hj : j ∈ s) : 0 ≤ (j : ℤ)+t ∧ (j : ℤ)+t < (k : ℤ) := by
    by_contra hc
    exact (Nat.not_lt_of_ge (hfill _ hc)) (Finset.mem_filter.mp hj).2
  have heq j (hj : j ∈ s) : (f j : ℤ) = (j : ℤ)+t := Int.toNat_of_nonneg (hin j hj).1
  have hcard : s.card ≤ ((Finset.range k).filter (fun j : ℕ => ¬ len (j : ℤ) ≤ L)).card := by
    apply Finset.card_le_card_of_injOn f
    · intro j hj
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩
      · exact_mod_cast (heq j hj).trans_lt (hin j hj).2
      · rw [heq j hj]
        exact Nat.not_le_of_lt (Finset.mem_filter.mp hj).2
    · intro j hj j' hj' hf
      have := congrArg (fun n : ℕ => (n : ℤ)) hf
      rw [heq j hj, heq j' hj'] at this
      omega
  exact (Nat.mul_le_mul_left _ hcard).trans
    (long_gap_count (Finset.range k) (fun j => len (j : ℤ)) L)

/-- A uniform bound on average gap length implies a compact closure for the
    empirical laws on the original countable discrete labels. -/
theorem compressed_empirical_compact {L X N : Type*}
    [TopologicalSpace L] [DiscreteTopology L] [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [MeasurableSpace (ℤ → L × X)] [BorelSpace (ℤ → L × X)]
    (length : L → ℕ) (hfinite : ∀ B, Set.Finite {l : L | length l ≤ B})
    (k : N → ℕ) (hk : ∀ i, 0 < k i)
    (p : N → ℤ → L × X) (fill bound : ℕ)
    (hfill : ∀ i j, ¬ (0 ≤ j ∧ j < (k i : ℤ)) → length (p i j).1 ≤ fill)
    (hmean : ∀ i, ∑ j ∈ Finset.range (k i), length (p i (j : ℤ)).1 ≤ bound * k i) :
    IsCompact (closure (Set.range (fun i => empirical (k i) (hk i) (fun j => shiftPath (j : ℤ) (p i))))) := by
  classical
  apply compact_closure_of_coordinate_cutoffs
  intro t ε hε
  by_cases he : ε = ∞
  · exact ⟨∅,Set.finite_empty,by simp [he]⟩
  have hεr : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' he
  obtain ⟨B,hB⟩ := exists_nat_gt ((bound : ℝ) / ε.toReal + fill)
  have hfillB : fill ≤ B := by
    have : 0 ≤ (bound : ℝ) / ε.toReal := div_nonneg (Nat.cast_nonneg _) hεr.le
    exact_mod_cast (show (fill : ℝ) ≤ B by linarith)
  have hBε : (bound : ℝ) ≤ ((B : ℝ)+1) * ε.toReal := by
    have hh : (bound : ℝ) / ε.toReal ≤ (B : ℝ)+1 := by linarith [Nat.cast_nonneg (α := ℝ) fill]
    exact (div_le_iff₀ hεr).mp hh
  let K := {l : L | length l ≤ B}
  refine ⟨K,hfinite B,?_⟩
  rintro ν ⟨i,rfl⟩
  let q : ℕ → ℤ → L × X := fun j => shiftPath (j : ℤ) (p i)
  let E : Set (ℤ → L × X) := {x | (x t).1 ∉ K}
  have hE : MeasurableSet E := ((isOpen_discrete Kᶜ).preimage (continuous_fst.comp (continuous_apply t))).measurableSet
  have hh := shifted_tail_count (fun j => length (p i j).1) (k i) B t
    (fun j hj => (hfill i j hj).trans hfillB)
  have hh' := hh.trans (hmean i)
  let μ := empirical (k i) (hk i) q
  change (μ : Measure _) E ≤ ε
  apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) he).mp
  rw [show (μ : Measure _) E = _ from empirical_apply (k i) (hk i) q E hE]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  let m := ((Finset.range (k i)).filter (fun j : ℕ => B < length (p i ((j : ℤ)+t)).1)).card
  have hcard : ((Finset.range (k i)).filter fun j => q j ∈ E).card = m := by
    apply congrArg Finset.card
    ext j
    simp [q, shiftPath, E, K, Nat.not_le, Int.add_comm]
  rw [hcard]
  have hkr : 0 < (k i : ℝ) := Nat.cast_pos.mpr (hk i)
  have hreal : ((B : ℝ)+1) * (m : ℝ) ≤ (bound : ℝ) * (k i : ℝ) := by
    exact_mod_cast hh'
  have hmul : ((B : ℝ)+1) * (m : ℝ) ≤ ((B : ℝ)+1) * (ε.toReal * (k i : ℝ)) := by
    calc
      _ ≤ (bound : ℝ) * (k i : ℝ) := hreal
      _ ≤ (((B : ℝ)+1) * ε.toReal) * (k i : ℝ) := mul_le_mul_of_nonneg_right hBε hkr.le
      _ = _ := by ring
  have hc := (mul_le_mul_iff_of_pos_left (by positivity : 0 < (B : ℝ)+1)).mp hmul
  rw [← div_eq_inv_mul]
  exact (div_le_iff₀ hkr).mpr hc

end Width

