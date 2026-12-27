import Width.Empirical
import Mathlib.Dynamics.BirkhoffSum.Maximal
import Mathlib.MeasureTheory.Measure.Real

namespace Width.Generic

open Filter Function MeasureTheory Set
open scoped BigOperators Classical ENNReal

variable {Ω : Type*}

/-- Frequency in the prefix of length `n + 1`. -/
noncomputable def frequency (u : ℕ → Ω) (A : Set Ω) (n : ℕ) : ℝ≥0∞ :=
  (↑(n + 1) : ℝ≥0∞)⁻¹ * ↑((Finset.range (n + 1)).filter (fun j => u j ∈ A)).card

noncomputable def frequencyReal (u : ℕ → Ω) (A : Set Ω) (n : ℕ) : ℝ :=
  (↑(n + 1) : ℝ)⁻¹ * ↑((Finset.range (n + 1)).filter (fun j => u j ∈ A)).card

theorem empirical_apply_eq_frequency [MeasurableSpace Ω] (u : ℕ → Ω)
    (A : Set Ω) (hA : MeasurableSet A) (n : ℕ) :
    (Width.empirical (n + 1) (Nat.succ_pos n) u : Measure Ω) A = frequency u A n :=
  Width.empirical_apply (n + 1) (Nat.succ_pos n) u A hA

theorem ofReal_frequencyReal (u : ℕ → Ω) (A : Set Ω) (n : ℕ) :
    ENNReal.ofReal (frequencyReal u A n) = frequency u A n := by
  rw [frequencyReal, frequency, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos (by positivity)]
  simp only [ENNReal.ofReal_natCast]

theorem frequencyReal_eq_average (T : Ω → Ω) (A : Set Ω) (z : Ω) (n : ℕ) :
    frequencyReal (fun j => T^[j] z) A n =
      birkhoffAverage ℝ T (A.indicator fun _ => (1 : ℝ)) (n + 1) z := by
  simp [frequencyReal, birkhoffAverage, birkhoffSum, smul_eq_mul, Set.indicator_apply, Finset.sum_boole]

theorem frequencyReal_add_compl (T : Ω → Ω) (z : Ω) (A : Set Ω) (n : ℕ) :
    frequencyReal (fun j => T^[j] z) A n + frequencyReal (fun j => T^[j] z) Aᶜ n = 1 := by
  rw [frequencyReal_eq_average, frequencyReal_eq_average, ← birkhoffAverage_add_apply]
  have hsum : A.indicator (fun _ => (1 : ℝ)) + Aᶜ.indicator (fun _ => 1) = fun _ => 1 := by
    funext x
    by_cases hx : x ∈ A <;> simp [hx]
  rw [hsum, birkhoffAverage_const ℝ]

/-- Starting points with some prefix exceeding the specified frequency. -/
def highFrequency (T : Ω → Ω) (A : Set Ω) (a : ℝ) : Set Ω :=
  {z | ∃ n, a < frequencyReal (fun j => T^[j] z) A n}

private theorem highFrequency_eq (T : Ω → Ω) (A : Set Ω) {a : ℝ} (ha : 0 ≤ a) :
    highFrequency T A a = {z | (a : EReal) < birkhoffAverageSup T (A.indicator fun _ => (1 : ℝ)) z} := by
  ext z
  simp only [highFrequency, Set.mem_ofPred_eq, frequencyReal_eq_average, birkhoffAverageSup,
    lt_iSup_iff, EReal.coe_lt_coe_iff]
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨n + 1, hn⟩
  · rintro ⟨n, hn⟩
    cases n with
    | zero => exact (ha.not_gt (by simpa using hn)).elim
    | succ n => exact ⟨n, hn⟩

variable [MeasurableSpace Ω] {μ : Measure Ω} {T : Ω → Ω}

/-- The maximal ergodic inequality for one indicator, in prefix-count form. -/
theorem highFrequency_bound [IsFiniteMeasure μ] (hT : MeasurePreserving T μ μ)
    {A : Set Ω} (hA : MeasurableSet A) {a : ℝ} (ha : 0 ≤ a) :
    a * μ.real (highFrequency T A a) ≤ μ.real A := by
  let g : Ω → ℝ := A.indicator fun _ => 1
  have hg : Integrable g μ := (integrable_const (1 : ℝ)).indicator hA
  rw [highFrequency_eq T A ha]
  calc
    _ ≤ ∫ z in {z | (a : EReal) < birkhoffAverageSup T g z}, g z ∂μ :=
      mul_measureReal_lt_birkhoffAverageSup_le_integral μ hT hg a ha
    _ ≤ ∫ z, g z ∂μ := setIntegral_le_integral hg
      (ae_of_all _ fun z => indicator_nonneg (fun _ _ => zero_le_one) _)
    _ = _ := by simp [g, integral_indicator hA]

/-- From a positive-measure event one can choose a point in any conull class
whose return frequency is bounded below in every nonempty prefix. -/
theorem exists_all_prefix_returns [IsProbabilityMeasure μ] (hT : MeasurePreserving T μ μ)
    {A : Set Ω} (hA : MeasurableSet A) (hpos : μ A ≠ 0)
    {h : Ω → Prop} (hh : ∀ᵐ z ∂μ, h z) :
    ∃ z ∈ A, h z ∧ ∃ c : ℝ≥0∞, 0 < c ∧ ∀ n,
      c ≤ frequency (fun j => T^[j] z) A n := by
  have hApos : 0 < μ.real A :=
    lt_of_le_of_ne (by positivity) (Ne.symm fun h => hpos ((measureReal_eq_zero_iff (μ := μ)).mp h))
  have hcomp : μ.real Aᶜ = 1 - μ.real A := by simp [measureReal_compl hA]
  let a := (1 + μ.real Aᶜ) / 2
  have ha0 : 0 < a := by dsimp [a]; positivity
  have ha1 : a < 1 := by dsimp [a]; linarith
  have hab : μ.real (highFrequency T Aᶜ a) < 1 := by
    have hb := highFrequency_bound hT hA.compl ha0.le
    by_contra! hge
    have hle : a ≤ μ.real Aᶜ :=
      (by simpa using mul_le_mul_of_nonneg_left hge ha0.le : a ≤ a * μ.real (highFrequency T Aᶜ a)).trans hb
    dsimp [a] at hle
    linarith
  obtain ⟨z, hz, hgood⟩ : ∃ z, h z ∧ z ∉ highFrequency T Aᶜ a := by
    by_contra! hbad
    have hlarge : μ Set.univ ≤ μ (highFrequency T Aᶜ a) := by
      apply measure_mono_ae
      exact hh.mono (fun z hz _ => hbad z hz)
    have hlarge' := ENNReal.toReal_mono (measure_ne_top _ _) hlarge
    change μ.real Set.univ ≤ μ.real (highFrequency T Aᶜ a) at hlarge'
    exact hab.not_ge (by simpa using hlarge')
  have hg (n : ℕ) : frequencyReal (fun j => T^[j] z) Aᶜ n ≤ a :=
    le_of_not_gt fun hgt => hgood ⟨n, hgt⟩
  have hzA : z ∈ A := by
    by_contra hzA
    have h := hg 0
    have he : frequencyReal (fun j => T^[j] z) Aᶜ 0 = 1 := by
      rw [frequencyReal_eq_average]
      simp [birkhoffAverage, hzA]
    exact ha1.not_ge (he ▸ h)
  refine ⟨z, hzA, hz, ENNReal.ofReal (1 - a), ENNReal.ofReal_pos.mpr (sub_pos.mpr ha1), fun n => ?_⟩
  rw [← ofReal_frequencyReal]
  apply ENNReal.ofReal_le_ofReal
  have hsum := frequencyReal_add_compl T z A n
  linarith [hg n]

#print axioms exists_all_prefix_returns

end Width.Generic
