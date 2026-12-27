import Network.ZeroInfoBoundary

namespace Network

open Set Filter MeasureTheory ProbabilityTheory
open scoped _root_.Topology ENNReal NNReal

theorem finite_scalar_support_zero_dimension {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Icc (0:ℝ) 1)ᶜ = 0) (K : Finset ℝ) (hK : ∀ᵐ x ∂μ, x ∈ K) :
    formatUpperInfoDimension μ = 0 := by
  classical
  rw [(format_upper_info_dimension μ hμ).1,formatPrefixUpperDimension]
  simp only [Nat.cast_ofNat,Real.logb_self_eq_one (by norm_num : (1:ℝ) < 2),mul_one]
  have bound (j : ℕ) : formatPrefixEntropy μ 2 j ≤ Real.logb 2 K.card := by
    let L := formatPrefix 2 j
    let S := K.image L
    have outside (i : Fin (2^j)) (hi : i ∉ S) : atomMass μ L i = 0 := by
      unfold atomMass
      have hn : ∀ᵐ x ∂μ, ¬ x ∈ L ⁻¹' {i} := by
        filter_upwards [hK] with x hx he
        exact hi (Finset.mem_image.mpr ⟨x,hx,he⟩)
      rw [ae_iff] at hn
      have hzero : μ (L ⁻¹' {i}) = 0 := by simpa only [not_not,Set.ofPred_mem_eq] using hn
      rw [hzero,ENNReal.toReal_zero]
    have hsum : ∑ i ∈ S, atomMass μ L i = 1 := by
      rw [Finset.sum_subset (Finset.subset_univ S) (fun i _ => outside i)]
      exact atomMass_sum μ (formatPrefix_measurable 2 j)
    have hcard : 0 < S.card := Finset.card_pos.mpr (by
      by_contra hn
      simp [Finset.not_nonempty_iff_eq_empty.mp hn] at hsum)
    unfold formatPrefixEntropy shannonBits shannon Real.logb
    apply div_le_div_of_nonneg_right _ (Real.log_nonneg (by norm_num))
    rw [← Finset.sum_subset (s₁ := S) (Finset.subset_univ S) (fun i _ hi => by
      rw [outside i hi,Real.negMulLog_zero])]
    exact (negMulLog_sum_le_log_card S _ (fun i _ => atomMass_nonneg μ L i) hsum).trans
      (Real.log_le_log (by exact_mod_cast hcard) (by exact_mod_cast Finset.card_image_le))
  have ht : Tendsto (fun j : ℕ => formatPrefixEntropy μ 2 j / (j:ℝ)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_natCast_atTop_atTop.const_div_atTop (Real.logb 2 K.card))
      (fun j => (formatPrefixEntropy_dyadic_bounds μ hμ j).1 |> fun h => div_nonneg h (Nat.cast_nonneg j))
      (fun j => div_le_div_of_nonneg_right (bound j) (Nat.cast_nonneg j))
  exact ht.limsup_eq

namespace ZeroInfoExample

/-- Gate 0 is the source, gate 1 requests its group but has no inputs. -/
def disconnected : Topology 1 2 where
  raw := Fin.cases {0} (fun _ => ∅)
  incoming := fun _ => ∅
  demand := Fin.cases none (fun _ => some 0)
  earlier _ _ h := (Finset.notMem_empty _ h).elim
  incomingWire _ _ h := (Finset.notMem_empty _ h).elim

def pure : FormatPureSources disconnected where
  source v := v = 0
  root _ _ := rfl
  localRaw v h := by subst v; decide
  wire v h := by subst v; rfl
  noRaw v h := by
    refine Fin.cases (fun h => (h rfl).elim) (fun _ _ => rfl) v h

theorem unreachable : ¬ RawReach disconnected 0 1 := by
  intro h
  cases h with
  | raw hm => exact Finset.notMem_empty _ hm
  | step hm _ => exact Finset.notMem_empty _ hm

noncomputable def fair : Measure ℝ :=
  (1/2 : ℝ≥0∞) • Measure.dirac 0 + (1/2 : ℝ≥0∞) • Measure.dirac 1

instance : IsProbabilityMeasure fair := by
  constructor
  norm_num [fair,ENNReal.div_eq_inv_mul]
  rw [← mul_two,ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]

theorem fair_support : fair (Icc (0:ℝ) 1)ᶜ = 0 := by
  simp [fair,Measure.dirac_apply']

theorem fair_zero_dimension : formatUpperInfoDimension fair = 0 := by
  apply finite_scalar_support_zero_dimension fair_support {0,1}
  rw [ae_iff]
  simp [fair,show (0:ℝ) ≠ 1 by norm_num]

private theorem fair_integral (f : ℝ → ℝ) :
    ∫ x, f x ∂fair = (f 0 + f 1) / 2 := by
  have hi (a : ℝ) : Integrable f ((1/2 : ℝ≥0∞) • Measure.dirac a) :=
    (integrable_dirac (a := a) (f := f) (by simp)).smul_measure (by norm_num)
  rw [fair,integral_add_measure (hi 0) (hi 1)]
  simp only [integral_smul_measure,integral_dirac,smul_eq_mul,ENNReal.toReal_div,ENNReal.toReal_one,
    ENNReal.toReal_ofNat]
  ring

theorem fair_variance : variance id fair = 1/4 := by
  rw [variance_eq_sub (scalar_memLp_of_interval fair_support),fair_integral,fair_integral]
  norm_num

theorem block_error_floor {d : Fin 1 → ℕ} {b : Fin 2 → ℕ} (hd : 0 < d 0)
    (f : Analog disconnected d b) (hf : ∀ v, Measurable (f v)) :
    (1/4 : ℝ≥0∞) ≤ normalizedMSE disconnected fair f := by
  have h := unreachable_block_loss f hf (scalar_memLp_of_interval fair_support) 0 1 rfl unreachable
    (by simpa [Fin.sum_univ_one] using hd)
  rw [fair_variance,Fin.sum_univ_one,div_self (by exact_mod_cast hd.ne'),ENNReal.ofReal_one,one_mul] at h
  simpa [ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ)<4)] using h

noncomputable def testRate : Rate disconnected := (fun _ => 1,0)

theorem uncorrected_formula_fails :
    testRate ∈ (scaleSource disconnected (formatUpperInfoDimension fair)) ⁻¹'
        DiscreteVanishingRegion disconnected ∧
      testRate ∉ FormatPureRMSRegion pure fair ∧
      testRate ∈ FormatPureRMSRegion pure (Measure.dirac 0) := by
  have hn : testRate ∈ nonnegativeRates disconnected :=
    ⟨fun _ => zero_le_one,fun _ => le_rfl⟩
  refine ⟨by rw [fair_zero_dimension]; exact nonnegative_mem_zero_discrete_preimage hn,
    ?_,(format_pure_point_region pure 0).symm ▸ hn⟩
  intro h
  have hp : 0 < variance id fair := by rw [fair_variance]; norm_num
  have hr := unreachable_positive_variance_converse pure (scalar_memLp_of_interval fair_support) hp h
  have hno : ¬ Routable disconnected 0 := fun h => unreachable (h 1 rfl)
  have hh := hr.2 0 hno
  exact one_ne_zero hh

#print axioms Network.ZeroInfoExample.uncorrected_formula_fails
#print axioms Network.ZeroInfoExample.block_error_floor

end ZeroInfoExample
end Network
