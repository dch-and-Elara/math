import Generic.Maximal
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.Topology.Instances.ENNReal.Lemmas

namespace Width.Generic

open Filter Function MeasureTheory Set
open scoped Classical ENNReal Topology

variable {Ω L : Type*} [MeasurableSpace Ω] [Countable L]
variable {μ : Measure Ω} [IsFiniteMeasure μ]

/-- Finite label sets capture arbitrarily much of the law of a countable
observable. Measurability is stated for preimages of all label sets. -/
theorem exists_finite_small_tail (q : Ω → L)
    (hq : ∀ K : Set L, MeasurableSet (q ⁻¹' K)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : Set L, K.Finite ∧ μ.real (q ⁻¹' Kᶜ) < δ := by
  obtain ⟨e, he⟩ := Countable.exists_injective_nat L
  let K (n : ℕ) := e ⁻¹' Set.Iio n
  let B (n : ℕ) := q ⁻¹' (K n)ᶜ
  have hanti : Antitone B := by
    intro i j hij z hz
    exact fun hi : e (q z) < i => hz (hi.trans_le hij)
  have htotal : (⋂ n, B n) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro z hz
    exact (Set.mem_iInter.mp hz (e (q z) + 1)) (Nat.lt_succ_self _)
  have ht : Tendsto (μ ∘ B) atTop (𝓝 0) := by
    have hnull (n : ℕ) : NullMeasurableSet (B n) μ := (hq (K n)ᶜ).nullMeasurableSet
    have h := tendsto_measure_iInter_atTop (μ := μ) hnull hanti ⟨0, measure_ne_top _ _⟩
    rwa [htotal, measure_empty] at h
  have ht' : Tendsto (fun n => μ.real (B n)) atTop (𝓝 0) := by
    simpa only [comp_def, Measure.real, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht
  obtain ⟨n, hn⟩ := (ht'.eventually_lt_const hδ).exists
  exact ⟨K n, (Set.finite_Iio_nat n).preimage he.injOn, hn⟩

omit [MeasurableSpace Ω] [Countable L] in
theorem frequencyReal_preimage (u : ℕ → Ω) (q : Ω → L) (K : Set L) (n : ℕ) :
    frequencyReal u (q ⁻¹' K) n = frequencyReal (fun j => q (u j)) K n := by
  rfl

/-- For one positive threshold, almost every orbit has a finite label
cutoff that works for all prefix lengths. -/
theorem ae_prefix_tight_real {T : Ω → Ω} (hT : MeasurePreserving T μ μ) (q : Ω → L)
    (hq : ∀ K : Set L, MeasurableSet (q ⁻¹' K)) {a : ℝ} (ha : 0 < a) :
    ∀ᵐ z ∂μ, ∃ K : Set L, K.Finite ∧ ∀ n,
      frequencyReal (fun j => q (T^[j] z)) Kᶜ n ≤ a := by
  rw [ae_iff]
  let bad : Set Ω := {z | ¬ ∃ K : Set L, K.Finite ∧ ∀ n,
    frequencyReal (fun j => q (T^[j] z)) Kᶜ n ≤ a}
  change μ bad = 0
  apply (measureReal_eq_zero_iff (μ := μ)).mp
  by_contra hne
  have hp : 0 < μ.real bad := lt_of_le_of_ne (by positivity) (Ne.symm hne)
  obtain ⟨K, hK, hsmall⟩ := exists_finite_small_tail (μ := μ) q hq (mul_pos ha hp)
  have hsub : bad ⊆ highFrequency T (q ⁻¹' Kᶜ) a := by
    intro z hz
    by_contra hz'
    apply hz
    refine ⟨K, hK, fun n => le_of_not_gt fun hn => hz' ⟨n, ?_⟩⟩
    simpa only [frequencyReal_preimage] using hn
  have hbound := highFrequency_bound hT (hq Kᶜ) ha.le
  exact hsmall.not_ge ((mul_le_mul_of_nonneg_left (measureReal_mono hsub) ha.le).trans hbound)

/-- A single conull set works for all positive ENNReal thresholds. -/
theorem ae_prefix_tight {T : Ω → Ω} (hT : MeasurePreserving T μ μ) (q : Ω → L)
    (hq : ∀ K : Set L, MeasurableSet (q ⁻¹' K)) :
    ∀ᵐ z ∂μ, ∀ ε : ℝ≥0∞, 0 < ε → ∃ K : Set L, K.Finite ∧ ∀ n,
      frequency (fun j => q (T^[j] z)) Kᶜ n ≤ ε := by
  have h (k : ℕ) := ae_prefix_tight_real hT q hq
    (a := (↑(k + 1) : ℝ)⁻¹) (by positivity)
  filter_upwards [ae_all_iff.mpr h] with z hz ε hε
  have ht : Tendsto (fun k : ℕ => (↑(k + 1) : ℝ≥0∞)⁻¹) atTop (𝓝 0) :=
    ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
  obtain ⟨k, hk⟩ := (ht.eventually_lt_const hε).exists
  obtain ⟨K, hK, hbound⟩ := hz k
  refine ⟨K, hK, fun n => ?_⟩
  have hcast : ENNReal.ofReal (↑(k + 1) : ℝ)⁻¹ = (↑(k + 1) : ℝ≥0∞)⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_natCast]
  rw [← ofReal_frequencyReal]
  exact (ENNReal.ofReal_le_ofReal (hbound n)).trans (hcast ▸ hk.le)

#print axioms ae_prefix_tight

end Width.Generic
