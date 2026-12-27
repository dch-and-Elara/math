import Network.SourceLevelEntropy
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Tactic.FinCases

namespace Network.Cantor
open MeasureTheory Filter Finset
open scoped _root_.Topology ENNReal
open scoped Classical

/-- The fair burst starting at k³ consists of exactly k specified levels. -/
def burst (i : ℕ) := ∃ k j : ℕ, j < k ∧ i = k^3+j

noncomputable def bursts (n : ℕ) := (range n).filter burst

theorem bursts_card (n m : ℕ) (hn : n < (m+1)^3) : (bursts n).card ≤ (m+1)^2 := by
  let A := range (m+1)
  have hsub : bursts n ⊆ (A ×ˢ A).image (fun z => z.1^3+z.2) := by
    intro i hi
    obtain ⟨hi,k,j,hj,rfl⟩ := mem_filter.mp hi
    have hk : k < m+1 := by
      by_contra! h
      have h1 := Nat.pow_le_pow_left h 3
      have h2 := mem_range.mp hi
      omega
    exact mem_image.mpr ⟨(k,j),mem_product.mpr ⟨mem_range.mpr hk,mem_range.mpr (hj.trans hk)⟩,rfl⟩
  exact (card_le_card hsub).trans (card_image_le.trans (by simp [A,sq]))

theorem bursts_density :
    Tendsto (fun n : ℕ => ((bursts n).card : ℝ)/n) atTop (𝓝 0) := by
  have hex (n : ℕ) : ∃ m : ℕ, m^3 ≤ n ∧ n < (m+1)^3 := by
    have hh : ∃ k : ℕ, n < (k+1)^3 :=
      ⟨n, lt_of_lt_of_le (Nat.lt_succ_self n) (Nat.le_self_pow (by decide) (n+1))⟩
    refine ⟨Nat.find hh,?_,Nat.find_spec hh⟩
    rcases Nat.eq_zero_or_pos (Nat.find hh) with h|h
    · simp [h]
    · have hm := Nat.find_min hh (Nat.sub_lt h Nat.one_pos)
      rwa [Nat.sub_add_cancel h,not_lt] at hm
  choose m hm hm' using hex
  have ht : Tendsto m atTop atTop := by
    refine tendsto_atTop.mpr fun k => ?_
    filter_upwards [eventually_ge_atTop (k^3)] with n hn
    exact Nat.le_of_lt_succ (lt_of_not_ge fun h =>
      (hm' n).not_ge ((Nat.pow_le_pow_left h _).trans hn))
  have hmt : Tendsto (fun n => (m n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp ht
  apply squeeze_zero' (Eventually.of_forall fun _ => by positivity) _ (hmt.const_div_atTop 4)
  filter_upwards [ht.eventually_ge_atTop 1, eventually_gt_atTop 0] with n hn hn'
  have h1 : (1:ℝ) ≤ m n := by exact_mod_cast hn
  have h2 : (m n : ℝ)^3 ≤ n := by exact_mod_cast hm n
  have h3 : ((bursts n).card:ℝ) ≤ ((m n:ℝ)+1)^2 := by exact_mod_cast bursts_card n _ (hm' n)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h4 := pow_le_pow_left₀ (by positivity : 0 ≤ (m n:ℝ)+1)
    (by linarith : (m n:ℝ)+1 ≤ 2*(m n:ℝ)) 2
  linarith [mul_le_mul_of_nonneg_right (h3.trans h4) (Nat.cast_nonneg (m n) (α := ℝ))]

noncomputable def bias (i : ℕ) : ℝ := 1 / ((i:ℝ)+2)
theorem bias_bounds (i : ℕ) : 0 < bias i ∧ bias i < 1 :=
  ⟨by unfold bias; positivity, (div_lt_one (by positivity : (0:ℝ) < i+2)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) i])⟩

noncomputable def quiet (i : ℕ) : Measure (Fin 2) :=
  ENNReal.ofReal (bias i) • Measure.dirac 0 + ENNReal.ofReal (1-bias i) • Measure.dirac 1

instance quiet_probability (i : ℕ) : IsProbabilityMeasure (quiet i) := by
  obtain ⟨hp,hp'⟩ := bias_bounds i
  constructor
  simp [quiet,← ENNReal.ofReal_add hp.le (sub_nonneg.mpr hp'.le)]

theorem quiet_entropy (i : ℕ) : bitEntropy (quiet i) =
    (Real.negMulLog (bias i) + Real.negMulLog (1-bias i)) / Real.log 2 := by
  obtain ⟨hp,hp'⟩ := bias_bounds i
  simp [bitEntropy,shannonBits,shannon,Fin.sum_univ_two,bitMass,quiet,
    ENNReal.toReal_ofReal hp.le,ENNReal.toReal_ofReal (sub_nonneg.mpr hp'.le)]

theorem quiet_limit : Tendsto (fun i => bitEntropy (quiet i)) atTop (𝓝 0) := by
  have hh : Tendsto bias atTop (𝓝 0) :=
    (tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop).const_div_atTop 1
  have h := ((Real.continuous_negMulLog.continuousAt.tendsto.comp hh).add
    (Real.continuous_negMulLog.continuousAt.tendsto.comp (hh.const_sub 1))).div_const (Real.log 2)
  simpa only [quiet_entropy,sub_zero,Function.comp_def,Real.negMulLog_zero,Real.negMulLog_one,
    zero_add,zero_div] using h

noncomputable def sparse (i : ℕ) := if burst i then fair else quiet i

instance sparse_probability (i : ℕ) : IsProbabilityMeasure (sparse i) := by
  unfold sparse
  split <;> infer_instance

theorem sparse_positive (i : ℕ) (b : Fin 2) : 0 < sparse i {b} := by
  obtain ⟨hp,hp'⟩ := bias_bounds i
  unfold sparse
  split
  · simp
  · fin_cases b <;> simp [quiet,hp,sub_pos.mpr hp']

theorem sparse_bursts (m : ℕ) : ∃ l, ∀ i < m, sparse (l+i) = fair :=
  ⟨m^3,fun i hi => ite_eq_left (show burst (m^3+i) from ⟨m,i,hi,rfl⟩)⟩

theorem sparse_average :
    Tendsto (fun j : ℕ => (∑ i ∈ range j, bitEntropy (sparse i)) / j) atTop (𝓝 0) := by
  have h := quiet_limit.cesaro.add bursts_density
  rw [add_zero] at h
  apply squeeze_zero (fun j => div_nonneg (sum_nonneg fun i _ => bit_nonneg _) (Nat.cast_nonneg _))
    _ h
  intro j
  have he : ∑ i ∈ range j, bitEntropy (sparse i) ≤
      ∑ i ∈ range j, (bitEntropy (quiet i) + if burst i then (1:ℝ) else 0) := by
    apply sum_le_sum
    intro i _
    by_cases h : burst i
    · simpa [sparse,h,bit_fair] using bit_nonneg (quiet i)
    · simp [sparse,h]
  rw [sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul,mul_one] at he
  rw [← div_eq_inv_mul,← add_div]
  exact div_le_div_of_nonneg_right he (Nat.cast_nonneg _)

#print axioms Network.Cantor.sparse_average
end Network.Cantor
