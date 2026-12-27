import Network.FormatPackets

namespace Network

open Set MeasureTheory Filter Finset
open scoped _root_.Topology ENNReal NNReal

noncomputable def formatPrefixRepresentative (B j : ℕ) (x : ℝ) : ℝ :=
  prefixIndex B j x / (B : ℝ)^j

theorem formatPrefixRepresentative_mem {B j : ℕ} (hB : 0 < B) (x : ℝ) :
    formatPrefixRepresentative B j x ∈ Set.Ico 0 1 := by
  have hp : 0 < B^j := pow_pos hB _
  have hp' : (0 : ℝ) < (B : ℝ)^j := by exact_mod_cast hp
  refine ⟨div_nonneg (Nat.cast_nonneg _) hp'.le, (div_lt_iff₀ hp').mpr ?_⟩
  rw [one_mul]
  have hi : prefixIndex B j x < B^j := (min_le_left _ _).trans_lt (Nat.sub_lt hp (by decide))
  exact_mod_cast hi

theorem formatPrefixRepresentative_error {B j : ℕ} (hB : 0 < B) {x : ℝ}
    (hx : x ∈ Set.Icc 0 1) :
    dist (formatPrefixRepresentative B j x) x ≤ ((B : ℝ)⁻¹)^j := by
  have hp : (0 : ℝ) < (B : ℝ)^j := by positivity
  obtain ⟨hl, hu⟩ := prefixIndex_bounds hB j hx
  have he : formatPrefixRepresentative B j x ≤ x := (div_le_iff₀ hp).mpr (by simpa [mul_comm] using hl)
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr he), neg_sub, inv_pow, ← one_div]
  apply (le_div_iff₀ hp).mpr
  calc
    _ = (B : ℝ)^j*x - prefixIndex B j x := by
      unfold formatPrefixRepresentative
      field_simp
    _ ≤ 1 := by linarith

theorem formatPrefixRepresentative_same_prefix {B j : ℕ} (hB : 0 < B) (x : ℝ) :
    prefixIndex B j (formatPrefixRepresentative B j x) = prefixIndex B j x := by
  have h := formatPrefixRepresentative_mem (j := j) hB x
  have hpow : (B : ℝ)^j ≠ 0 := by positivity
  rw [prefixIndex_of_lt_one hB j h.1 h.2, formatPrefixRepresentative, mul_div_cancel₀ _ hpow,
    Nat.floor_natCast]

theorem formatPrefix_earlier {B J j : ℕ} (hB : 0 < B) {x y : ℝ}
    (hx : x ∈ Set.Icc 0 1) (hy : y ∈ Set.Icc 0 1) (hj : j ≤ J)
    (h : prefixIndex B J x = prefixIndex B J y) :
    prefixIndex B j x = prefixIndex B j y := by
  induction J with
  | zero =>
    have : j = 0 := Nat.eq_zero_of_le_zero hj
    subst j
    exact h
  | succ J ih =>
    by_cases he : j = J+1
    · simpa [he] using h
    · apply ih (by omega)
      simpa only [prefixIndex_div hB J hx, prefixIndex_div hB J hy] using congrArg (· / B) h

theorem formatPrefixRepresentative_earlier {B J j : ℕ} (hB : 0 < B) {x : ℝ}
    (hx : x ∈ Set.Icc 0 1) (hj : j ≤ J) :
    prefixIndex B j (formatPrefixRepresentative B J x) = prefixIndex B j x := by
  have hz := formatPrefixRepresentative_mem (j := J) hB x
  exact formatPrefix_earlier hB ⟨hz.1, hz.2.le⟩ hx hj (formatPrefixRepresentative_same_prefix hB x)

variable {s d b : ℕ} {S : SideInfo s}

theorem formatMSE_from_accepted {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Set.Icc (0 : ℝ) 1)ᶜ = 0)
    (f : IndexCode S d b ℝ ℝ) (U : Set (Fin s → Block d)) (hUm : MeasurableSet U) {e : ℝ}
    (he : 0 ≤ e)
    (hI : ∀ i z k, f.decode i z k ∈ Set.Icc 0 1)
    (hU : ∀ x ∈ U, ∀ i k, dist (f.decode i (f.send x, fun j => x j) k) (x i k) ≤ e) :
    formatIndexMSE S μ f ≤ ENNReal.ofReal (e^2) + (iidSource μ (fun _ : Fin s => d)) Uᶜ := by
  let ν := iidSource μ (fun _ : Fin s => d)
  let M := ∑ _ : Fin s, d
  have hpoint (x : Fin s → Block d) (c : ℝ) (hc : 0 ≤ c)
      (h : ∀ i k, dist (f.decode i (f.send x, fun j => x j) k) (x i k) ≤ c) :
      (M : ℝ≥0∞)⁻¹ * ∑ i : Fin s, ∑ k : Fin d,
        ENNReal.ofReal ((f.decode i (f.send x, fun j => x j) k - x i k)^2) ≤
      ENNReal.ofReal (c^2) := by
    have hsq (i : Fin s) (k : Fin d) :
        ENNReal.ofReal ((f.decode i (f.send x, fun j => x j) k - x i k)^2) ≤ ENNReal.ofReal (c^2) := by
      have hi := h i k
      rw [Real.dist_eq] at hi
      apply ENNReal.ofReal_le_ofReal
      exact (sq_abs _).ge.trans (pow_le_pow_left₀ (abs_nonneg _) hi 2)
    have hsum : (∑ i : Fin s, ∑ k : Fin d, ENNReal.ofReal
        ((f.decode i (f.send x, fun j => x j) k - x i k)^2)) ≤
        (M : ℝ≥0∞) * ENNReal.ofReal (c^2) := by
      calc
        _ ≤ ∑ _ : Fin s, ∑ _ : Fin d, ENNReal.ofReal (c^2) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => hsq i k
        _ = _ := by simp [M, nsmul_eq_mul, Nat.cast_mul, mul_assoc]
    apply (mul_le_mul_right hsum _).trans
    by_cases hM : M = 0
    · simp [hM]
    · rw [← mul_assoc, ENNReal.inv_mul_cancel (show (M : ℝ≥0∞) ≠ 0 by exact_mod_cast hM) (ENNReal.natCast_ne_top M), one_mul]
  have hae := ae_supported_iid (d := fun _ : Fin s => d) measurableSet_Icc hμ
  unfold formatIndexMSE
  calc
    _ ≤ ∫⁻ x, ENNReal.ofReal (e^2) + Uᶜ.indicator 1 x ∂ν := by
      apply lintegral_mono_ae
      filter_upwards [hae] with x hx
      by_cases h : x ∈ U
      · rw [Set.indicator_of_notMem (fun hh : x ∈ Uᶜ => hh h), add_zero]
        exact hpoint x e he (hU x h)
      · have hh (i : Fin s) (k : Fin d) :
            dist (f.decode i (f.send x, fun j => x j) k) (x i k) ≤ 1 := by
          have hz := hI i (f.send x, fun j => x j) k
          rw [Real.dist_eq, abs_le]
          exact ⟨by linarith [hz.1, (hx i k).2], by linarith [hz.2, (hx i k).1]⟩
        have he' := hpoint x 1 zero_le_one hh
        simp only [one_pow, ENNReal.ofReal_one] at he'
        simp only [mem_compl_iff, h, not_false_eq_true, Set.indicator_of_mem, Pi.one_apply]
        exact he'.trans (le_add_self)
    _ = _ := by rw [lintegral_add_left measurable_const, lintegral_const,
      lintegral_indicator_one hUm.compl, measure_univ, mul_one]

#print axioms Network.formatPrefixRepresentative_earlier
#print axioms Network.formatMSE_from_accepted

end Network
