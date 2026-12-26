import BinEffort.Mass
import Gaussian.Retention

namespace Journal.BinEffort

open Journal.Gaussian Journal.Comparison Journal.Testing MeasureTheory Set
open scoped InnerProductSpace

variable {d n : ℕ}

private theorem zeroGain_projection_error (e x y : Signal d) {H C R w : ℝ}
    (hH : 0 ≤ H) (hHR : H ≤ C * R) (hw : 0 ≤ w)
    (hproj : |⟪e, x⟫_ℝ - ⟪e, y⟫_ℝ| ≤ w) :
    |zeroGain (H • e) x - zeroGain (H • e) y| ≤ 2 * C * R * w := by
  have hdiff : zeroGain (H • e) x - zeroGain (H • e) y =
      (2 * H) * (⟪e, x⟫_ℝ - ⟪e, y⟫_ℝ) := by
    simp only [Replacement.zeroGain_eq_inner, real_inner_smul_right,
      real_inner_comm x e, real_inner_comm y e]
    ring
  rw [hdiff, abs_mul, abs_of_nonneg (mul_nonneg (by norm_num) hH)]
  calc
    (2 * H) * |⟪e, x⟫_ℝ - ⟪e, y⟫_ℝ| ≤ (2 * H) * w :=
      mul_le_mul_of_nonneg_left hproj (by positivity)
    _ ≤ 2 * C * R * w := mul_le_mul_of_nonneg_right (by linarith) hw

/-- For one retained cell and full source bin, replacing the physical action
by the cell centre and taking the bin average changes the gain by at most
`(5 * C^2 + 2 * C) * R * w` per unit of retained probability. -/
theorem senderLaw_effort_bin_error (σ : ℝ) (p : FiniteQuantumPolicy d n)
    {W : Set (SenderMark d)} {T : Set (Signal d)}
    (hW : MeasurableSet W) (hT : MeasurableSet T) (hp : 0 < (sourceLaw d σ).real T)
    {e : Signal d} {H C R w : ℝ} (he : ‖e‖ = 1) (hH : 0 ≤ H) (hHR : H ≤ C * R)
    (hC : 0 ≤ C) (hw : 0 ≤ w) (hwR : w ≤ R)
    (hcell : ∀ m ∈ W, ‖m.1‖ ≤ C * R ∧ ‖m.2 - H • e‖ ≤ C * w)
    (hproj : ∀ x ∈ T, ∀ y ∈ T, |⟪e, x⟫_ℝ - ⟪e, y⟫_ℝ| ≤ w) :
    |(∫ m in W ∩ Prod.fst ⁻¹' T, zeroGain m.2 m.1 ∂senderLaw σ p.toNonSignaling) -
      (retainedConditionalBin p.toFiniteQuantumMeasurements (sourceLaw d σ) W T).trace.re *
        (∫ x in T, zeroGain (H • e) x ∂sourceLaw d σ)| ≤
      (5 * C ^ 2 + 2 * C) * R * w * (senderLaw σ p.toNonSignaling).real (W ∩ Prod.fst ⁻¹' T) := by
  let μ := sourceLaw d σ
  let ν := senderLaw σ p.toNonSignaling
  let E := W ∩ Prod.fst ⁻¹' T
  let a := H • e
  let f := fun m : SenderMark d => zeroGain m.2 m.1
  let g := zeroGain a
  let q := (∫ x in T, g x ∂μ) / μ.real T
  let D := (5 * C ^ 2 + 2 * C) * R * w
  have hE : MeasurableSet E := hW.inter (hT.preimage measurable_fst)
  have ha : ‖a‖ ≤ C * R := by
    simpa [a, norm_smul, Real.norm_eq_abs, abs_of_nonneg hH, he] using hHR
  have hg : IntegrableOn g T μ := (zeroGain_integrable σ a).integrableOn
  have hosc (m : SenderMark d) (hm : m ∈ E) (y : Signal d) (hy : y ∈ T) :
      |f m - g y| ≤ D := by
    obtain ⟨hx, hu⟩ := hcell m hm.1
    have hc : ‖a - m.2‖ ≤ C * w := by rw [norm_sub_rev]; exact hu
    have hact : |f m - g m.1| ≤ 5 * C ^ 2 * R * w := by
      change |zeroGain m.2 m.1 - zeroGain a m.1| ≤ _
      rw [abs_sub_comm]
      calc
        |zeroGain a m.1 - zeroGain m.2 m.1| ≤ (4 * (C * R) + C * w) * (C * w) :=
          Replacement.zeroGain_sub_le hx ha hc
        _ ≤ (5 * (C * R)) * (C * w) := mul_le_mul_of_nonneg_right
          (by linarith [mul_le_mul_of_nonneg_left hwR hC]) (mul_nonneg hC hw)
        _ = 5 * C ^ 2 * R * w := by ring
    have hbin : |g m.1 - g y| ≤ 2 * C * R * w :=
      zeroGain_projection_error e m.1 y hH hHR hw (hproj m.1 hm.2 y hy)
    calc
      |f m - g y| = |(f m - g m.1) + (g m.1 - g y)| := by ring_nf
      _ ≤ |f m - g m.1| + |g m.1 - g y| := abs_add_le _ _
      _ ≤ D := by dsimp [D]; linarith
  have hmean (m : SenderMark d) (hm : m ∈ E) : |f m - q| ≤ D := by
    have hlo : μ.real T * (f m - D) ≤ ∫ x in T, g x ∂μ := by
      rw [← smul_eq_mul, ← setIntegral_const]
      exact setIntegral_mono_on (integrable_const _) hg hT fun y hy => by
        linarith [(abs_le.mp (hosc m hm y hy)).2]
    have hhi : (∫ x in T, g x ∂μ) ≤ μ.real T * (f m + D) := by
      rw [← smul_eq_mul, ← setIntegral_const]
      exact setIntegral_mono_on hg (integrable_const _) hT fun y hy => by
        linarith [(abs_le.mp (hosc m hm y hy)).1]
    have hlo' : f m - D ≤ q := (le_div_iff₀ hp).mpr (by simpa [mul_comm] using hlo)
    have hhi' : q ≤ f m + D := (div_le_iff₀ hp).mpr (by simpa [mul_comm] using hhi)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hf_meas : Measurable f := by dsimp [f, zeroGain]; fun_prop
  have hdiff : IntegrableOn (fun m => f m - q) E ν := by
    apply Integrable.of_bound (hf_meas.sub measurable_const).aestronglyMeasurable D
    filter_upwards [ae_restrict_mem (μ := ν) hE] with m hm
    change ‖f m - q‖ ≤ D
    simpa only [Real.norm_eq_abs] using hmean m hm
  have hf : IntegrableOn f E ν := by
    have hadd : (fun m => f m - q) + (fun _ => q) = f := by
      funext m
      exact sub_add_cancel (f m) q
    rw [← hadd]
    exact hdiff.add (integrable_const q)
  have hconst : IntegrableOn (fun _ => q) E ν := integrable_const _
  have herr : |(∫ m in E, f m ∂ν) - ν.real E * q| ≤ D * ν.real E := by
    rw [← smul_eq_mul, ← setIntegral_const, ← integral_sub hf hconst, ← Real.norm_eq_abs]
    calc
      ‖∫ m in E, (f m - q) ∂ν‖ ≤ ∫ m in E, ‖f m - q‖ ∂ν :=
        norm_integral_le_integral_norm _
      _ ≤ ∫ _ in E, D ∂ν := setIntegral_mono_on hdiff.norm (integrable_const _) hE
        (fun m hm => by simpa only [Real.norm_eq_abs] using hmean m hm)
      _ = D * ν.real E := by rw [setIntegral_const, smul_eq_mul, mul_comm]
  have hmass := retainedConditionalBin_trace_mul σ p hW hT hp
  have hweighted : ν.real E * q =
      (retainedConditionalBin p.toFiniteQuantumMeasurements μ W T).trace.re *
        (∫ x in T, g x ∂μ) := by
    change (μ.real T * (retainedConditionalBin p.toFiniteQuantumMeasurements μ W T).trace.re =
      ν.real E) at hmass
    rw [← hmass]
    dsimp only [q]
    have hμ : μ.real T ≠ 0 := hp.ne'
    field_simp [hμ]
  rw [hweighted] at herr
  exact herr

theorem senderLaw_effort_bin_error_rpow (σ : ℝ) (p : FiniteQuantumPolicy d n)
    {W : Set (SenderMark d)} {T : Set (Signal d)}
    (hW : MeasurableSet W) (hT : MeasurableSet T) (hp : 0 < (sourceLaw d σ).real T)
    {e : Signal d} {H C R t ζ : ℝ} (he : ‖e‖ = 1) (hH : 0 ≤ H) (hHR : H ≤ C * R)
    (hC : 0 ≤ C) (ht : 0 ≤ t) (hwR : t ^ ζ ≤ R)
    (hcell : ∀ m ∈ W, ‖m.1‖ ≤ C * R ∧ ‖m.2 - H • e‖ ≤ C * t ^ ζ)
    (hproj : ∀ x ∈ T, ∀ y ∈ T, |⟪e, x⟫_ℝ - ⟪e, y⟫_ℝ| ≤ t ^ ζ) :
    |(∫ m in W ∩ Prod.fst ⁻¹' T, zeroGain m.2 m.1 ∂senderLaw σ p.toNonSignaling) -
      (retainedConditionalBin p.toFiniteQuantumMeasurements (sourceLaw d σ) W T).trace.re *
        (∫ x in T, zeroGain (H • e) x ∂sourceLaw d σ)| ≤
      (5 * C ^ 2 + 2 * C) * R * t ^ ζ *
        (senderLaw σ p.toNonSignaling).real (W ∩ Prod.fst ⁻¹' T) :=
  senderLaw_effort_bin_error σ p hW hT hp he hH hHR hC (Real.rpow_nonneg ht _) hwR hcell hproj

/-- The retained potential integral on the physical transcript pulls back
along the sender mark with its original Gaussian sender law. -/
theorem actualLaw_potential_senderMark (σ : ℝ) (p : NonSignalingPolicy d)
    {E : Set (SenderMark d)} (hE : MeasurableSet E) :
    (∫ s in senderMark ⁻¹' E, physicalPotential s ∂actualLaw σ p) =
      ∫ m in E, zeroGain m.2 m.1 ∂senderLaw σ p := by
  have hf : Measurable (fun m : SenderMark d => zeroGain m.2 m.1) := by
    unfold zeroGain
    fun_prop
  rw [← actualLaw_map_senderMark]
  exact (setIntegral_map hE hf.aestronglyMeasurable measurable_senderMark.aemeasurable).symm

/-- The same error bound on the transcript event of the physical strategy. -/
theorem actualLaw_effort_bin_error (σ : ℝ) (p : FiniteQuantumPolicy d n)
    {W : Set (SenderMark d)} {T : Set (Signal d)}
    (hW : MeasurableSet W) (hT : MeasurableSet T) (hp : 0 < (sourceLaw d σ).real T)
    {e : Signal d} {H C R t ζ : ℝ} (he : ‖e‖ = 1) (hH : 0 ≤ H) (hHR : H ≤ C * R)
    (hC : 0 ≤ C) (ht : 0 ≤ t) (hwR : t ^ ζ ≤ R)
    (hcell : ∀ m ∈ W, ‖m.1‖ ≤ C * R ∧ ‖m.2 - H • e‖ ≤ C * t ^ ζ)
    (hproj : ∀ x ∈ T, ∀ y ∈ T, |⟪e, x⟫_ℝ - ⟪e, y⟫_ℝ| ≤ t ^ ζ) :
    |(∫ s in senderMark ⁻¹' (W ∩ Prod.fst ⁻¹' T), physicalPotential s
        ∂actualLaw σ p.toNonSignaling) -
      (retainedConditionalBin p.toFiniteQuantumMeasurements (sourceLaw d σ) W T).trace.re *
        (∫ x in T, zeroGain (H • e) x ∂sourceLaw d σ)| ≤
      (5 * C ^ 2 + 2 * C) * R * t ^ ζ *
        (actualLaw σ p.toNonSignaling).real (senderMark ⁻¹' (W ∩ Prod.fst ⁻¹' T)) := by
  rw [actualLaw_potential_senderMark σ _ (hW.inter (hT.preimage measurable_fst)),
    ← retainedConditionalBin_trace_mul_actualLaw σ p hW hT hp,
    retainedConditionalBin_trace_mul σ p hW hT hp]
  exact senderLaw_effort_bin_error_rpow σ p hW hT hp he hH hHR hC ht hwR hcell hproj

end Journal.BinEffort
