import Network.SlidingRadix
import Network.WindowLower

namespace Network

open Filter Set MeasureTheory
open scoped _root_.Topology

variable {K : Set ℝ} (T : SeparatedPartitions K) {μ : Measure ℝ} [IsProbabilityMeasure μ]

private theorem window_wire_overhead {Z : ℝ} (hZ : 1 ≤ Z) :
    ∃ B : ℝ, ∀ m : ℕ, ∃ k : ℕ, 0 < k ∧ 2 * windowBudget T Z m + 1 ≤ 2^k ∧
      (k : ℝ) ≤ B + m * windowScaleBits T := by
  let a := 4 * Z^2 * (T.diameter / T.separation)
  let C := 2*a + 2*Z + 3
  have hz : 0 < Z := zero_lt_one.trans_le hZ
  have ha : 0 ≤ a := by
    have hd := T.diameter_nonneg
    have hs := T.separation_pos
    unfold a
    positivity
  have hc : 0 < C := by unfold C; positivity
  have hlam := T.lambda_pos
  have hq : 1 ≤ 1 / T.lambda := (le_div_iff₀ hlam).mpr (by simpa using T.lambda_lt_one.le)
  refine ⟨Real.logb 2 C + 2, fun m => ?_⟩
  let p := 2 * windowBudget T Z m + 1
  have hp : 0 < p := Nat.succ_pos _
  have hp' : 0 < (p : ℝ) := Nat.cast_pos.mpr hp
  have hpC : (p : ℝ) ≤ C * (1/T.lambda)^m := by
    have h1 := mul_le_mul_of_nonneg_left (one_le_pow₀ hq (n := m))
      (show 0 ≤ 2*Z+3 by positivity)
    have h2 := Nat.ceil_lt_add_one (by positivity : 0 ≤ a * (1/T.lambda)^m + Z)
    unfold p windowBudget C
    push_cast
    change 2 * (⌈a * (1/T.lambda)^m + Z⌉₊ : ℝ) + 1 ≤ _
    linarith only [h1,h2]
  have hlog := (Real.logb_le_logb (b := 2) (by norm_num) hp' (by positivity)).mpr hpC
  rw [Real.logb_mul hc.ne' (by positivity), Real.logb_pow] at hlog
  let k := ⌈Real.logb 2 p⌉₊ + 1
  have hl : 0 ≤ Real.logb 2 p :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast (show 1 ≤ p from hp))
  have hlo : Real.logb 2 p ≤ k := (Nat.le_ceil _).trans (by unfold k; push_cast; linarith)
  refine ⟨k,Nat.succ_pos _,?_,?_⟩
  · have h : (p : ℝ) ≤ (2 : ℝ)^k := by
      apply (Real.logb_le_logb (b := 2) (by norm_num) hp' (by positivity)).mp
      rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]
      exact hlo
    exact_mod_cast h
  · unfold k windowScaleBits
    push_cast
    linarith [Nat.ceil_lt_add_one hl]

/-- Use the supremum at one long, fixed window. Both the quantizer overhead
    and the loss in the separated outer books are absorbed by strict slack. -/
theorem lower_window_radix (hμ : μ Kᶜ = 0) {Z u : ℝ} (hZ : 1 ≤ Z) (hu : 0 < u)
    (hu' : u < slidingDimension T μ hμ) :
    ∃ l m k : ℕ, 0 < k ∧ 2 * windowBudget T Z m + 1 ≤ 2^k ∧
      u*k*Real.log 2 ≤ windowEntropy T μ l m * Real.log 2 - 7 := by
  obtain ⟨B,hB⟩ := window_wire_overhead T hZ
  obtain ⟨r,hur,hr⟩ := exists_between hu'
  have hw := windowScaleBits_pos T
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ht : Tendsto (fun m : ℕ => (m : ℝ)*windowScaleBits T) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const hw
  have hgap := ht.atTop_mul_const (mul_pos (sub_pos.mpr hur) h2)
  obtain ⟨m,hm,hg,hpos⟩ := (((slidingDimension_tendsto T μ hμ).eventually
    (lt_mem_nhds hr)).and ((hgap.eventually_ge_atTop (u*B*Real.log 2 + 7)).and
      (ht.eventually_gt_atTop 0))).exists
  have hs := (lt_div_iff₀ hpos).mp hm
  have hex : ∃ l, r * ((m : ℝ)*windowScaleBits T) < windowEntropy T μ l m := by
    by_contra! h
    exact hs.not_ge (ciSup_le h)
  obtain ⟨l,hl⟩ := hex
  obtain ⟨k,hk,hp,hk'⟩ := hB m
  refine ⟨l,m,k,hk,hp,?_⟩
  linarith only [hg,mul_le_mul_of_nonneg_left hk' (mul_pos hu h2).le,
    mul_le_mul_of_nonneg_right hl.le h2.le]

#print axioms Network.lower_window_radix

end Network
