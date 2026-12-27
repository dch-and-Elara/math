import Network.FormatPureRMSZero
import Network.FormatPureRMSAffine

namespace Network

open Set Filter MeasureTheory
open scoped _root_.Topology NNReal

variable {s n : ℕ} {G : Topology s n}

def nonnegativeRates (G : Topology s n) : Set (Rate G) :=
  {z | (∀ i, 0 ≤ z.1 i) ∧ ∀ w, 0 ≤ z.2 w}

theorem isClosed_nonnegativeRates : IsClosed (nonnegativeRates G) := by
  have he : nonnegativeRates G =
      (⋂ i : Fin s, (fun z : Rate G => z.1 i) ⁻¹' Ici 0) ∩
      (⋂ w : Wire G, (fun z : Rate G => z.2 w) ⁻¹' Ici 0) := by
    ext z
    simp [nonnegativeRates]
  rw [he]
  exact (isClosed_iInter fun i => isClosed_Ici.preimage ((continuous_apply i).comp continuous_fst)).inter
    (isClosed_iInter fun w => isClosed_Ici.preimage ((continuous_apply w).comp continuous_snd))

theorem formatPureRMSRegion_nonnegative (P : FormatPureSources G) (μ : Measure ℝ) :
    FormatPureRMSRegion P μ ⊆ nonnegativeRates G := by
  apply closure_minimal _ isClosed_nonnegativeRates
  rintro z ⟨d,b,N,R,L,F,_,hN,_,_,_,hz⟩
  refine ⟨fun i => ?_,fun w => ?_⟩
  · exact le_of_tendsto_of_tendsto' tendsto_const_nhds ((continuous_apply i).continuousAt.tendsto.comp
      (continuous_fst.continuousAt.tendsto.comp hz)) (fun j => div_nonneg (Nat.cast_nonneg _) (hN j).le)
  · exact le_of_tendsto_of_tendsto' tendsto_const_nhds ((continuous_apply w).continuousAt.tendsto.comp
      (continuous_snd.continuousAt.tendsto.comp hz)) (fun j => div_nonneg (Nat.cast_nonneg _) (hN j).le)

/-- Normalize a nondegenerate compact interval. Preserve both the actual
asymptotic RMS region and upper information dimension. -/
theorem format_pure_normalize_interval (P : FormatPureSources G)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (l : ℝ) (w : NNReal) (hw : 0 < w)
    (hν : ν (Icc l (l+(w:ℝ)))ᶜ = 0) :
    ∃ μ : Measure ℝ, ∃ _ : IsProbabilityMeasure μ,
      μ (Icc (0:ℝ) 1)ᶜ = 0 ∧
      formatIntervalUpperInfoDimension ν l w = formatUpperInfoDimension μ ∧
      FormatPureRMSRegion P ν = FormatPureRMSRegion P μ := by
  let h (x : ℝ) := l+(w:ℝ)*x
  let g (x : ℝ) := -(l/(w:ℝ))+((w⁻¹:NNReal):ℝ)*x
  have hw' : (0:ℝ) < w := by exact_mod_cast hw
  have affine (a : ℝ) (v : NNReal) : LipschitzWith v (fun x : ℝ => a+(v:ℝ)*x) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp only [Real.dist_eq]
    rw [show a+(v:ℝ)*x - (a+(v:ℝ)*y) = (v:ℝ)*(x-y) by ring,abs_mul,abs_of_nonneg v.coe_nonneg]
  have hh : LipschitzWith w h := affine _ _
  have hg : LipschitzWith w⁻¹ g := affine _ _
  have hgh : Function.LeftInverse g h := by intro x; dsimp [g,h]; field_simp; ring
  have hhg : Function.LeftInverse h g := by intro x; dsimp [g,h]; field_simp; ring
  have hc (x y : ℝ) : h x-h y = (w:ℝ)*(x-y) := by dsimp [h]; ring
  have gc (x y : ℝ) : g x-g y = ((w⁻¹:NNReal):ℝ)*(x-y) := by dsimp [g]; ring
  let μ := ν.map g
  have hgM : Measurable g := hg.continuous.measurable
  have : IsProbabilityMeasure μ := by dsimp [μ]; infer_instance
  have hμ : μ (Icc (0:ℝ) 1)ᶜ = 0 := by
    change ν.map g (Icc (0:ℝ) 1)ᶜ = 0
    rw [Measure.map_apply hg.continuous.measurable measurableSet_Icc.compl]
    apply measure_mono_null _ hν
    intro x hx he
    have ge : g x = (x-l)/(w:ℝ) := by dsimp [g]; field_simp; ring
    exact hx ⟨by rw [ge]; exact div_nonneg (sub_nonneg.mpr he.1) hw'.le,
      by rw [ge]; exact (div_le_iff₀ hw').mpr (by linarith only [he.2])⟩
  have hmap : μ.map h = ν := by
    change (ν.map g).map h = ν
    rw [Measure.map_map hh.continuous.measurable hg.continuous.measurable,
      show h ∘ g = id from funext hhg,Measure.map_id]
  have hdim := format_affine_information_dimension μ hμ l hw'
  change formatIntervalUpperInfoDimension (μ.map h) l w = formatUpperInfoDimension μ at hdim
  rw [hmap] at hdim
  have ha := format_pure_change_limits P μ hg hh hgh hc
  have hb := format_pure_change_limits P ν hh hg hhg gc
  rw [hmap] at ha
  exact ⟨μ,inferInstance,hμ,hdim,le_antisymm (closure_mono hb) (closure_mono ha)⟩

/-- The routed zero information dimension theorem in original units. -/
theorem format_pure_zero_interval_routed_region (P : FormatPureSources G)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (l : ℝ) (w : NNReal) (hw : 0 < w)
    (hν : ν (Icc l (l+(w:ℝ)))ᶜ = 0)
    (hα : formatIntervalUpperInfoDimension ν l w = 0)
    {c : Fin n → ℕ} (f : Discrete G (fun _ => 1) c 2 2) (hf : ZeroError G f) :
    FormatPureRMSRegion P ν = nonnegativeRates G := by
  obtain ⟨μ,hprob,hμ,hdim,hr⟩ := format_pure_normalize_interval P ν l w hw hν
  let := hprob
  rw [hr]
  exact format_pure_zero_routed_region hμ P (hdim ▸ hα) f hf

#print axioms Network.format_pure_zero_interval_routed_region

end Network
