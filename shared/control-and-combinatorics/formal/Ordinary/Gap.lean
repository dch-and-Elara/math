import Forests.Fractional
import Mathlib.Analysis.SpecificLimits.Basic

namespace Journal.Forests

open Filter
open scoped Topology

/-- The integer covering value minus the fractional covering value. -/
noncomputable def splitGap (k t : ℕ) : ℝ :=
  ((k + 1 : ℕ) : ℝ) - splitValue k t

/-- The smallest integer t strictly above the manuscript's threshold. -/
def splitMinimumT (k : ℕ) : ℕ := 3 * k * (k - 1) / 2 + 1

theorem splitMinimumT_above_threshold (k : ℕ) :
    3 * k * (k - 1) / 2 < splitMinimumT k := Nat.lt_succ_self _

private theorem splitValue_real {k t : ℕ} (hk : 2 ≤ k) :
    splitValue k t = (3 * (k : ℝ) * (t : ℝ)) / (3 * (t : ℝ) + (k : ℝ) - 1) := by
  unfold splitValue
  push_cast [Nat.cast_sub (show 1 ≤ 3 * t + k by omega)]
  rfl

private theorem splitDen_pos {k t : ℕ} (hk : 2 ≤ k) :
    0 < 3 * (t : ℝ) + (k : ℝ) - 1 := by
  have hk' : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have ht' : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg _
  linarith

theorem splitValue_bounds_nat {k t : ℕ} (hk : 2 ≤ k) (ht : 3 * k * (k - 1) / 2 < t) :
    ((k - 1 : ℕ) : ℝ) < splitValue k t ∧ splitValue k t < (k : ℝ) := by
  have hk' : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hp : 0 < (k : ℝ) * ((k : ℝ) - 1) :=
    mul_pos (by linarith) (by linarith)
  have hsquare : (k - 1) * (k - 1) ≤ k * (k - 1) :=
    Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  rw [Nat.mul_assoc] at ht
  have hsmall : (k - 1) * (k - 1) < 3 * t := by omega
  have hsmall' :
      ((k : ℝ) - 1) * ((k : ℝ) - 1) < 3 * (t : ℝ) := by
    have hcast : (((k - 1) * (k - 1) : ℕ) : ℝ) < ((3 * t : ℕ) : ℝ) := by
      exact_mod_cast hsmall
    simpa only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub (show 1 ≤ k by omega),
      Nat.cast_one] using hcast
  rw [splitValue_real hk, Nat.cast_sub (show 1 ≤ k by omega), Nat.cast_one]
  have hd := splitDen_pos (t := t) hk
  refine ⟨(lt_div_iff₀ hd).mpr ?_, (div_lt_iff₀ hd).mpr ?_⟩
  · nlinarith only [hsmall']
  · nlinarith only [hp]

theorem splitValue_two_four : splitValue 2 4 = (24 : ℝ) / 13 := by
  norm_num [splitValue]

theorem splitGap_two_four : splitGap 2 4 = (15 : ℝ) / 13 := by
  norm_num [splitGap, splitValue_two_four]

theorem splitGap_formula {k t : ℕ} (hk : 2 ≤ k) :
    splitGap k t = 1 + ((k * (k - 1) : ℕ) : ℝ) / ((3 * t + k - 1 : ℕ) : ℝ) := by
  rw [splitGap, splitValue_real hk]
  push_cast [Nat.cast_sub (show 1 ≤ 3 * t + k by omega), Nat.cast_sub (show 1 ≤ k by omega)]
  field_simp [(splitDen_pos (t := t) hk).ne']
  ring

private theorem splitMinimumT_real {k : ℕ} (hk : 2 ≤ k) :
    (splitMinimumT k : ℝ) = (3 : ℝ) / 2 * (k : ℝ) * ((k : ℝ) - 1) + 1 := by
  have heven : Even (3 * k * (k - 1)) := by
    rw [Nat.mul_assoc]
    exact Nat.even_mul.mpr (Or.inr (Nat.even_mul_pred_self k))
  have hcast := congrArg (fun n : ℕ => (n : ℝ)) (Nat.two_mul_div_two_of_even heven)
  push_cast [Nat.cast_sub (show 1 ≤ k by omega)] at hcast
  unfold splitMinimumT
  push_cast
  linarith only [hcast]

private theorem splitGap_normalized {k : ℕ} (hk : 2 ≤ k) :
    splitGap k (splitMinimumT k) =
      1 + 1 / ((9 : ℝ) / 2 + (1 + 2 / (k : ℝ)) * ((k : ℝ) - 1)⁻¹) := by
  have hk' : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have h0 : (0 : ℝ) < (k : ℝ) := by linarith
  have h1 : 0 < (k : ℝ) - 1 := by linarith
  have hn : 0 < (9 : ℝ) / 2 + (1 + 2 / (k : ℝ)) * ((k : ℝ) - 1)⁻¹ := by positivity
  have hd := splitDen_pos (t := splitMinimumT k) hk
  rw [splitGap_formula hk]
  push_cast [Nat.cast_sub (show 1 ≤ 3 * splitMinimumT k + k by omega),
    Nat.cast_sub (show 1 ≤ k by omega)]
  rw [splitMinimumT_real hk] at hd ⊢
  congr 1
  apply (div_eq_div_iff hd.ne' hn.ne').mpr
  rw [one_mul]
  field_simp [h0.ne', h1.ne']
  ring

theorem splitGap_minimum_tendsto :
    Tendsto (fun k : ℕ => splitGap k (splitMinimumT k)) atTop (𝓝 ((11 : ℝ) / 9)) := by
  have hpred : Tendsto (fun k : ℕ => (k : ℝ) - 1) atTop atTop := by
    simpa [sub_eq_add_neg] using
      tendsto_atTop_add_const_right atTop (-1 : ℝ) (tendsto_natCast_atTop_atTop (R := ℝ))
  have hinv : Tendsto (fun k : ℕ => ((k : ℝ) - 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hpred
  have hcorr : Tendsto (fun k : ℕ => (1 + 2 / (k : ℝ)) * ((k : ℝ) - 1)⁻¹) atTop (𝓝 0) := by
    simpa only [add_zero, mul_zero] using
      (tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ))).mul hinv
  have hden : Tendsto (fun k : ℕ => (9 : ℝ) / 2 + (1 + 2 / (k : ℝ)) * ((k : ℝ) - 1)⁻¹)
      atTop (𝓝 ((9 : ℝ) / 2)) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := (9 : ℝ) / 2)).add hcorr
  have hlim : Tendsto (fun k : ℕ => 1 + 1 / ((9 : ℝ) / 2 +
      (1 + 2 / (k : ℝ)) * ((k : ℝ) - 1)⁻¹)) atTop (𝓝 ((11 : ℝ) / 9)) := by
    convert (tendsto_const_nhds (x := (1 : ℝ))).add
      ((tendsto_const_nhds (x := (1 : ℝ))).div hden (by norm_num)) using 1
    norm_num
  exact hlim.congr' ((eventually_ge_atTop 2).mono (fun k hk => (splitGap_normalized hk).symm))

#print axioms Journal.Forests.splitValue_bounds_nat
#print axioms Journal.Forests.splitValue_two_four
#print axioms Journal.Forests.splitGap_two_four
#print axioms Journal.Forests.splitGap_formula
#print axioms Journal.Forests.splitGap_minimum_tendsto

end Journal.Forests
