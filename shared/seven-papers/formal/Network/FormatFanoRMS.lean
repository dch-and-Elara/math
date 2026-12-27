import Network.FormatTheoremOne
import Network.FanoRates
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

namespace Network

open Set MeasureTheory Filter
open scoped _root_.Topology ENNReal

noncomputable def formatUnitUniform : Measure ℝ := volume.restrict (Icc (0:ℝ) 1)

instance : IsProbabilityMeasure formatUnitUniform := ⟨by
  simp [formatUnitUniform, Real.volume_Icc]⟩

theorem formatUnitUniform_supported : formatUnitUniform (Icc (0:ℝ) 1)ᶜ = 0 := by
  rw [formatUnitUniform, Measure.restrict_apply measurableSet_Icc.compl, compl_inter_self, measure_empty]

theorem format_unit_uniform_prefix_mass (n : ℕ) (i : Fin (2^n)) :
    atomMass formatUnitUniform (formatPrefix 2 n) i = ((2:ℝ)^n)⁻¹ := by
  let p := (2:ℝ)^n
  have hp : 0 < p := by dsimp [p]; positivity
  let a := (i.val:ℝ)/p
  let b := ((i.val:ℝ)+1)/p
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hb : b ≤ 1 := by
    apply (div_le_iff₀ hp).mpr
    have hi : ((i.val:ℝ)+1) ≤ p := by dsimp [p]; exact_mod_cast i.isLt
    simpa only [one_mul] using hi
  have hμ : formatUnitUniform (Ico a b) = volume (Ico a b) := by
    have hs : Ico a b ⊆ Icc (0:ℝ) 1 := fun _ hx => ⟨ha.trans hx.1,hx.2.le.trans hb⟩
    rw [formatUnitUniform, Measure.restrict_apply measurableSet_Ico, inter_eq_left.mpr hs]
  have hset : formatUnitUniform ((formatPrefix 2 n) ⁻¹' {i}) = formatUnitUniform (Ico a b) := by
    apply measure_congr
    have hK := ae_iff.mpr formatUnitUniform_supported
    have hone : ∀ᵐ x : ℝ ∂formatUnitUniform, x ≠ 1 := by
      apply ae_iff.mpr
      exact measure_mono_null (t := ({1} : Set ℝ)) (by simp) (by simp [formatUnitUniform])
    filter_upwards [hK,hone] with x hx hx1
    change formatPrefix 2 n x = i ↔ x ∈ Ico a b
    have hx0 : 0 ≤ x := hx.1
    have hxlt := lt_of_le_of_ne hx.2 hx1
    rw [← Fin.val_inj]
    change prefixIndex 2 n x = i.val ↔ x ∈ Ico a b
    rw [prefixIndex_of_lt_one (by decide) n hx0 hxlt]
    change ⌊p*x⌋₊ = i.val ↔ _
    rw [Nat.floor_eq_iff (mul_nonneg hp.le hx0)]
    change (_ ∧ _) ↔ a ≤ x ∧ x < b
    simp only [a,b,div_le_iff₀ hp,lt_div_iff₀ hp,mul_comm x p]
  have he : b-a = p⁻¹ := by dsimp [b,a]; field_simp; ring
  rw [atomMass, ← measureReal_def, measureReal_def, hset, hμ, Real.volume_Ico, he,
    ENNReal.toReal_ofReal (by positivity)]

theorem format_unit_uniform_information_dimension : formatUpperInfoDimension formatUnitUniform = 1 := by
  rw [(format_upper_info_dimension formatUnitUniform formatUnitUniform_supported).1]
  have hh (n : ℕ) : formatPrefixEntropy formatUnitUniform 2 n = n := by
    unfold formatPrefixEntropy shannonBits shannon
    simp_rw [format_unit_uniform_prefix_mass, Real.negMulLog, Real.log_inv, Real.log_pow, neg_mul_neg]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    have hn : (2:ℝ)^n ≠ 0 := by positivity
    have hl : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    field_simp
  unfold formatPrefixUpperDimension
  simp only [hh, Nat.cast_ofNat, Real.logb_self_eq_one (by norm_num : (1:ℝ)<2), mul_one]
  rw [limsup_congr (show (fun n : ℕ => (n:ℝ)/(n:ℝ)) =ᶠ[atTop] (fun _ => (1:ℝ)) from by
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    exact div_self (by exact_mod_cast hn.ne'))]
  exact limsup_const (f := (atTop : Filter ℕ)) (1:ℝ)

theorem format_fano_uniform_RMS (q : ℕ) :
    FormatIndexRMSRegion (fanoIndex q) formatUnitUniform = Ici ((3:ℝ)^q) := by
  have hi : IsLeast (IndexBinaryRegion (fanoIndex q)) (formatBinaryInf (fanoIndex q)) := by
    refine ⟨csInf_mem_closure (formatBinaryRates_nonempty _) (formatBinaryRates_bddBelow _), ?_⟩
    apply closure_minimal _ isClosed_Ici
    exact fun r hr => csInf_le (formatBinaryRates_bddBelow _) hr
  rw [format_RMS_rate (fanoIndex q) (by positivity) formatUnitUniform formatUnitUniform_supported,
    format_unit_uniform_information_dimension, one_mul, hi.unique (fanoPower_binary_least q)]

#print axioms Network.format_unit_uniform_information_dimension
#print axioms Network.format_fano_uniform_RMS

end Network
