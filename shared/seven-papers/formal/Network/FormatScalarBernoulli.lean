import Network.FormatLawStatistics
import Network.Bernoulli

namespace Network

open Set MeasureTheory
open scoped ENNReal

variable {s d b : ℕ} {S : SideInfo s} {D : FormatDefinability} {T : FormatLawChartTheory 1 D}

private def formatScalarCoordinate : ℝ ≃ᵐ Block 1 :=
  (MeasurableEquiv.funUnique (Fin 1) ℝ).symm

private def formatScalarArray (s d : ℕ) : (Fin s → Fin d → ℝ) ≃ᵐ (Fin s → Fin d → Block 1) :=
  MeasurableEquiv.piCongrRight fun _ => MeasurableEquiv.piCongrRight fun _ => formatScalarCoordinate

private def formatScalarPorts (i : Fin s)
    (z : Block b × ((j : S i) → Fin d → Block 1)) : Block b × ((j : S i) → Block d) :=
  (z.1,fun j k => z.2 j k 0)

private def formatScalarCoordinateCode (f : IndexCode S d b ℝ ℝ) : IndexCode S d b (Block 1) ℝ where
  send x := f.send fun i k => x i k 0
  decode i z k _ := f.decode i (formatScalarPorts i z) k

private theorem format_scalar_coordinate_code_allowed
    (hpre : ∀ {X Y : Type} {g : X → Y} {U : Set Y}, D.Map g → D.Rel U → D.Rel (g ⁻¹' U))
    (f : IndexCode S d b ℝ ℝ) (hf : ∀ i, FormatPiecewise D (f.decode i)) :
    FormatLawCode D (formatScalarCoordinateCode f) := by
  intro i
  let P := Block b × ((j : S i) → Fin d → Block 1)
  have hside (j : S i) : D.Map (fun (z : P) => z.2 j) := D.comp D.snd (D.eval j)
  have hsymbol (j : S i) (k : Fin d) : D.Map (fun (z : P) => z.2 j k) :=
    D.comp (hside j) (D.eval k)
  have hp : D.Map (formatScalarPorts (d := d) (b := b) (S := S) i) :=
    D.pair D.fst (D.tuple fun j => D.tuple fun k => D.comp (hsymbol j k) (D.eval (0 : Fin 1)))
  have he : D.Map (fun (x : Block d) k (_ : Fin 1) => x k) :=
    D.tuple fun k => D.tuple fun _ => D.eval k
  obtain ⟨I,hI,U,g,hcover,hg⟩ := hf i
  refine ⟨I,hI,fun j => formatScalarPorts i ⁻¹' U j,fun j z k _ => g j (formatScalarPorts i z) k,
    fun z => hcover (formatScalarPorts i z),?_⟩
  intro j
  exact ⟨hpre hp (hg j).1,D.comp (D.comp hp (hg j).2.1) he,
    fun z hz => congrArg (fun (y : Block d) k (_ : Fin 1) => y k) ((hg j).2.2 hz)⟩

/-- One-coordinate packing preserves the simultaneous success event under
    the actual iid law, including when it is viewed as an outer measure event. -/
private theorem format_scalar_coordinate_success (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (f : IndexCode S d b ℝ ℝ) :
    formatLawBlock s d (μ.map formatScalarCoordinate) (formatLawWin (formatScalarCoordinateCode f)) =
      formatScalarIID μ s d (formatScalarWin f) := by
  let row := MeasurableEquiv.piCongrRight (fun _ : Fin d => formatScalarCoordinate)
  let ν := Measure.pi (fun _ : Fin d => μ)
  have hrow : ν.map row = Measure.pi (fun _ : Fin d => μ.map formatScalarCoordinate) :=
    Measure.pi_map_pi (fun _ => formatScalarCoordinate.measurable.aemeasurable)
  have hmap : (formatScalarIID μ s d).map (formatScalarArray s d) =
      formatLawBlock s d (μ.map formatScalarCoordinate) := by
    change (Measure.pi (fun _ : Fin s => ν)).map (fun x i => row (x i)) = _
    rw [Measure.pi_map_pi (fun _ => row.measurable.aemeasurable)]
    simp only [hrow,formatLawBlock]
  rw [← hmap,(formatScalarArray s d).map_apply]
  congr 1
  ext x
  change (∀ i : Fin s, (fun k (_ : Fin 1) => f.decode i (f.send x,fun j => x j) k) =
      (fun k (_ : Fin 1) => x i k)) ↔ ∀ i, f.decode i (f.send x,fun j => x j) = x i
  constructor
  · intro h i
    funext k
    exact congrFun (congrFun (h i) k) 0
  · intro h i
    funext k l
    exact congrFun (h i) k

private theorem format_scalar_coordinate_nonatom_mass (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (L : FormatLayeredAtlas D T (μ.map formatScalarCoordinate))
    (hfinite : ∀ A, T.Below 0 A → A.Finite) (hsingle : ∀ x, T.Below 0 {x}) :
    (μ.map formatScalarCoordinate).real (formatScalarRankOne L.atlas) =
      μ.real (formatScalarAtoms μ)ᶜ := by
  let e := formatScalarCoordinate
  let ν := μ.map e
  have hmean : formatAtlasMean L.atlas ν = ν.real (formatScalarRankOne L.atlas) := by
    unfold formatAtlasMean
    simp_rw [format_scalar_rank_indicator L.atlas L.rank_le]
    exact integral_indicator_one (format_scalar_rank_one_measurable L.atlas L.tag_measurable)
  rw [← hmean,format_law_scalar_mean L hfinite hsingle]
  change (μ.map e).real {x | (μ.map e) {x} = 0} = _
  have hsing (x : ℝ) : (μ.map e) {e x} = μ {x} := by
    rw [e.map_apply]
    congr 1
    ext y
    simp [e.injective.eq_iff]
  rw [Measure.real,e.map_apply,show e ⁻¹' {x | (μ.map e) {x} = 0} = (formatScalarAtoms μ)ᶜ by
    ext x
    simp [formatScalarAtoms,hsing]]
  rfl

private theorem format_scalar_law_diagram (H : FormatLawRateGeometry D T)
    (μ : Measure (Block 1)) [IsProbabilityMeasure μ] (L : FormatLayeredAtlas D T μ)
    (f : IndexCode S d b (Block 1) ℝ) (hf : FormatLawCode D f) :
    FormatScalarMaskLinear L.atlas μ f :=
  fun mask hwin => format_law_mask_linear H μ L f hf mask hwin

/-- Section 4.2 with the Bernoulli parameter given by the non-atomic mass
    of the original scalar law. Positive-success masks and the linear
    width bound are derived from the same actual code. -/
theorem format_scalar_law_success_kl (H : FormatLawRateGeometry D T)
    (hpre : ∀ {X Y : Type} {g : X → Y} {U : Set Y}, D.Map g → D.Rel U → D.Rel (g ⁻¹' U))
    (hfinite : ∀ A, T.Below 0 A → A.Finite) (hsingle : ∀ x, T.Below 0 {x})
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (f : IndexCode S d b ℝ ℝ)
    (hf : ∀ i, FormatPiecewise D (f.decode i)) {r : ℝ}
    (hr : 0 < r) (hrs : r < μ.real (formatScalarAtoms μ)ᶜ) (hs : μ.real (formatScalarAtoms μ)ᶜ < 1)
    (hwidth : (b : ℝ) < formatLinearRate S * (⌊r*d⌋₊ : ℕ)) :
    (formatScalarIID μ s d).real (formatScalarWin f) ≤
      s * Real.exp (-(d : ℝ) * formatBernoulliKL r (μ.real (formatScalarAtoms μ)ᶜ)) := by
  let ν := μ.map formatScalarCoordinate
  have : IsProbabilityMeasure ν := by dsimp [ν]; infer_instance
  obtain ⟨L⟩ := format_maximal_layers_to_atlas D T ν
  have hmass := format_scalar_coordinate_nonatom_mass μ L hfinite hsingle
  have hcode := format_scalar_coordinate_code_allowed hpre f hf
  have h := format_scalar_mask_success_kl L.atlas L.tag_measurable L.rank_le ν
    (formatScalarCoordinateCode f) (format_scalar_law_diagram H ν L _ hcode) hr
    (by rw [hmass]; exact hrs) (by rw [hmass]; exact hs) hwidth
    (fun g hg => format_linear_rate_le g hg)
  change (formatLawBlock s d ν).real (formatLawWin (formatScalarCoordinateCode f)) ≤ _ at h
  rw [hmass] at h
  exact (congrArg ENNReal.toReal (format_scalar_coordinate_success μ f)).symm.le.trans h

/-- At non-atomic mass one the scalar code has zero exact success probability
    whenever its physical width is below the full linear bound. -/
theorem format_scalar_law_success_zero (H : FormatLawRateGeometry D T)
    (hpre : ∀ {X Y : Type} {g : X → Y} {U : Set Y}, D.Map g → D.Rel U → D.Rel (g ⁻¹' U))
    (hfinite : ∀ A, T.Below 0 A → A.Finite) (hsingle : ∀ x, T.Below 0 {x})
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (f : IndexCode S d b ℝ ℝ)
    (hf : ∀ i, FormatPiecewise D (f.decode i))
    (hs : μ.real (formatScalarAtoms μ)ᶜ = 1) (hwidth : (b : ℝ) < formatLinearRate S*d) :
    formatScalarIID μ s d (formatScalarWin f) = 0 := by
  let ν := μ.map formatScalarCoordinate
  have : IsProbabilityMeasure ν := by dsimp [ν]; infer_instance
  obtain ⟨L⟩ := format_maximal_layers_to_atlas D T ν
  have hmass := format_scalar_coordinate_nonatom_mass μ L hfinite hsingle
  have hcode := format_scalar_coordinate_code_allowed hpre f hf
  have h := format_scalar_mask_success_zero L.atlas L.tag_measurable ν (formatScalarCoordinateCode f)
    (format_scalar_law_diagram H ν L _ hcode) (by rw [hmass]; exact hs) hwidth
    (fun g hg => format_linear_rate_le g hg)
  exact (format_scalar_coordinate_success μ f).symm.trans h

/-- The probability-one endpoint follows automatically for an atomless
    scalar law. -/
theorem format_scalar_law_atomless_success_zero (H : FormatLawRateGeometry D T)
    (hpre : ∀ {X Y : Type} {g : X → Y} {U : Set Y}, D.Map g → D.Rel U → D.Rel (g ⁻¹' U))
    (hfinite : ∀ A, T.Below 0 A → A.Finite) (hsingle : ∀ x, T.Below 0 {x})
    (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ] (f : IndexCode S d b ℝ ℝ)
    (hf : ∀ i, FormatPiecewise D (f.decode i)) (hwidth : (b : ℝ) < formatLinearRate S*d) :
    formatScalarIID μ s d (formatScalarWin f) = 0 := by
  apply format_scalar_law_success_zero H hpre hfinite hsingle μ f hf _ hwidth
  have hA : formatScalarAtoms μ = ∅ := by ext x; simp [formatScalarAtoms]
  simp [hA]

#print axioms Network.format_scalar_law_success_kl
#print axioms Network.format_scalar_law_success_zero
#print axioms Network.format_scalar_law_atomless_success_zero

end Network
