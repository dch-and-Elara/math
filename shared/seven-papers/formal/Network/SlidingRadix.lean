import Network.ChunkError
import Network.Subcritical

namespace Network

open Filter Set MeasureTheory
open scoped _root_.Topology

variable {K : Set ℝ} (T : SeparatedPartitions K) {μ : Measure ℝ} [IsProbabilityMeasure μ]

theorem slidingDimension_nonneg (hμ : μ Kᶜ = 0) : 0 ≤ slidingDimension T μ hμ := by
  apply ge_of_tendsto (slidingDimension_tendsto T μ hμ)
  exact Eventually.of_forall fun m => div_nonneg
    ((window_entropy_bounds T μ hμ 0 m).1.trans (maximal_window_ge T μ hμ 0 m))
    (mul_nonneg (Nat.cast_nonneg _) (windowScaleBits_pos T).le)

theorem window_power_budget (m k : ℕ) (h : (k : ℝ) + 2 ≤ m * windowScaleBits T) :
    T.lambda^m < 1 ∧ ((↑(2^k : ℕ) : ℝ) / (1 - T.lambda^m)) * T.lambda^m ≤ 1/2 := by
  have hl := T.lambda_pos
  have hpow : (2 : ℝ)^(k+2) ≤ (1/T.lambda)^m := by
    apply (Real.logb_le_logb (b := 2) (by norm_num) (by positivity) (by positivity)).mp
    rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    push_cast
    simpa [windowScaleBits] using h
  rw [div_pow, one_pow, le_div_iff₀ (by positivity), pow_add] at hpow
  have hh : T.lambda^m ≤ 1/4 := by
    have h1 := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := k)
    have hm := mul_le_mul_of_nonneg_right h1 (pow_pos hl m).le
    linarith
  have hlt : T.lambda^m < 1 := by linarith
  refine ⟨hlt, ?_⟩
  rw [div_mul_eq_mul_div, div_le_iff₀ (sub_pos.mpr hlt)]
  push_cast
  linarith

/-- Fix an integer number of binary bits per wire digit before taking the
    spatial limit. One nat of slack suffices uniformly in the depth. -/
theorem sliding_radix (hμ : μ Kᶜ = 0) {v : ℝ} (hv : slidingDimension T μ hμ < v) :
    ∃ m k : ℕ, 0 < k ∧ T.lambda^m < 1 ∧
      ((↑(2^k : ℕ) : ℝ) / (1 - T.lambda^m)) * T.lambda^m ≤ 1/2 ∧
      Real.log (T.size 0) ≤ v*k*Real.log 2 ∧
      ∀ l, windowEntropy T μ l m * Real.log 2 + 1 ≤ v*k*Real.log 2 := by
  let s := slidingDimension T μ hμ
  let t := (s+v)/2
  let w := windowScaleBits T
  have hs : 0 ≤ s := slidingDimension_nonneg T hμ
  have hst : s < t := by unfold t; change s < v at hv; linarith
  have htv : t < v := by unfold t; change s < v at hv; linarith
  have hv0 : 0 < v := (hs.trans_lt hst).trans htv
  have hw : 0 < w := windowScaleBits_pos T
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have htop : Tendsto (fun m : ℕ => (m : ℝ)*w) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const hw
  have h1 := htop.atTop_mul_const (mul_pos (sub_pos.mpr htv) h2)
  have h0 := htop.atTop_mul_const (mul_pos hv0 h2)
  obtain ⟨m,hm,hlarge,hgap,hstart⟩ := ((sliding_entropy_uniform_budget T μ hμ
    (sub_pos.mpr hst)).and ((htop.eventually_ge_atTop 4).and
    ((h1.eventually_ge_atTop (3*v*Real.log 2 + 1)).and
     (h0.eventually_ge_atTop (3*v*Real.log 2 + Real.log (T.size 0)))))).exists
  let k := ⌊(m : ℝ)*w⌋₊ - 2
  have hfloor : 4 ≤ ⌊(m : ℝ)*w⌋₊ := Nat.le_floor (by norm_num; exact hlarge)
  have hk : 0 < k := by dsimp [k]; omega
  have he : (k : ℝ)+2 = (⌊(m : ℝ)*w⌋₊ : ℝ) := by exact_mod_cast
    (show k+2 = ⌊(m : ℝ)*w⌋₊ by dsimp [k]; omega)
  have hk' : (k : ℝ)+2 ≤ m*w := he.trans_le (Nat.floor_le (by positivity))
  have hm' : (m : ℝ)*w < k+3 := by linarith [Nat.lt_floor_add_one ((m : ℝ)*w)]
  have hcost := mul_le_mul_of_nonneg_right hm'.le (mul_pos hv0 h2).le
  obtain ⟨hρ,hM⟩ := window_power_budget T m k hk'
  refine ⟨m,k,hk,hρ,hM,?_,fun l => ?_⟩
  · linarith
  · have hE : windowEntropy T μ l m ≤ t*(m*w) := by
      simpa only [show slidingDimension T μ hμ + (t-s) = t by unfold s; ring] using hm l
    linarith [mul_le_mul_of_nonneg_right hE h2.le]

theorem stream_source_budget {a d k p : ℕ} {v : ℝ} (hv : 0 < v) (hk : 0 < k)
    (hp : 0 < p) (hstart : Real.log p ≤ v*k*Real.log 2)
    (ha : (a : ℝ) ≤ d / (v*k)) :
    p^a ≤ 2^d ∧ Real.exp (a*(v*k*Real.log 2)) ≤ (2 : ℝ)^d := by
  have h2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have h := mul_le_mul_of_nonneg_right ((le_div_iff₀
    (by positivity : 0 < v*(k : ℝ))).mp ha) h2.le
  rw [mul_assoc] at h
  constructor
  · have hh : (p : ℝ)^a ≤ (2 : ℝ)^d := by
      apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
      rw [Real.log_pow,Real.log_pow]
      exact (mul_le_mul_of_nonneg_left hstart (Nat.cast_nonneg _)).trans h
    exact_mod_cast hh
  · rw [← Real.le_log_iff_exp_le (by positivity), Real.log_pow]
    exact h

#print axioms Network.sliding_radix

end Network
