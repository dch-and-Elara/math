import Network.FormatAtlasPacking

namespace Network

open Set MeasureTheory Filter
open scoped _root_.Topology

variable {s : ℕ} {S : SideInfo s}

/-- Replicate an ordinary real-linear diagram on disjoint coordinates. -/
theorem format_linear_parallel {d b : ℕ} (f : GraphLinearIndexCode S d b) (hf : GraphLinearExact f)
    (k : ℕ) : ∃ g : GraphLinearIndexCode S (k*d) (k*b), GraphLinearExact g := by
  let coord {n : ℕ} (t : Fin n) : Block n →ₗ[ℝ] ℝ := LinearMap.proj t
  let raw (j : Fin k) : (Fin s → Block (k*d)) →ₗ[ℝ] (Fin s → Block d) :=
    LinearMap.pi fun i => LinearMap.pi fun t =>
      (coord (finProdFinEquiv (j,t))).comp (LinearMap.proj i)
  let pack (i : Fin s) (j : Fin k) : Block (k*b) × ((a : S i) → Block (k*d)) →ₗ[ℝ]
      Block b × ((a : S i) → Block d) :=
    ((LinearMap.pi fun t : Fin b => (coord (finProdFinEquiv (j,t))).comp (LinearMap.fst ℝ _ _)).prod
      (LinearMap.pi fun a : S i => LinearMap.pi fun t : Fin d =>
        (coord (finProdFinEquiv (j,t))).comp ((LinearMap.proj a).comp (LinearMap.snd ℝ _ _))))
  let g : GraphLinearIndexCode S (k*d) (k*b) :=
    ⟨LinearMap.pi fun t => let u := finProdFinEquiv.symm t
        (coord u.2).comp (f.send.comp (raw u.1)),
      fun i => LinearMap.pi fun t => let u := finProdFinEquiv.symm t
        (coord u.2).comp ((f.receive i).comp (pack i u.1))⟩
  refine ⟨g,fun x i => ?_⟩
  funext t
  obtain ⟨⟨j,l⟩,rfl⟩ := finProdFinEquiv.surjective t
  have hpack : pack i j (g.send x,fun a => x a) = (f.send (raw j x),fun a : S i => raw j x a) := by
    apply Prod.ext
    · funext t
      change g.send x (finProdFinEquiv (j,t)) = f.send (raw j x) t
      simp only [g, LinearMap.pi_apply, Equiv.symm_apply_apply, LinearMap.comp_apply, coord,
        LinearMap.proj_apply]
    · rfl
  have hreceive : g.receive i (g.send x,fun a => x a) (finProdFinEquiv (j,l)) =
      f.receive i (pack i j (g.send x,fun a => x a)) l := by
    simp only [g, LinearMap.pi_apply, Equiv.symm_apply_apply, LinearMap.comp_apply, coord,
      LinearMap.proj_apply]
  rw [hreceive,hpack]
  exact congrFun (hf (raw j x) i) l

/-- The almost-sure upper construction in intrinsic chart coordinates at
    the rate of any chosen finite exact linear diagram. Padding and the
    one real metadata coordinate are accounted for in the actual width. -/
theorem format_atlas_ae_rate_with {A I : Type} [MeasurableSpace A] [MeasurableSpace I]
    [MeasurableSingletonClass I] [Encodable I] [Nonempty I]
    (atlas : FormatSymbolAtlas A I) (μ : Measure A) [IsProbabilityMeasure μ]
    (htag : Measurable atlas.tag) (hpack : ∀ i, Measurable (atlas.pack i))
    {m d b : ℕ} (hd : 0 < d) (hm : ∀ᵐ x ∂μ, atlas.rank (atlas.tag x) ≤ m)
    (f : GraphLinearIndexCode S d b) (hf : GraphLinearExact f)
    (OK : ∀ {d b}, IndexCode S d b A ℝ → Prop)
    (hOK : ∀ d r b (lin : GraphLinearIndexCode S r b), OK (formatMetadataCode
      (fun (x : Fin s → Fin d → A) i j => atlas.tag (x i j))
      (fun mask => formatAtlasMaskCharts atlas mask r) lin)) :
    ∃ (D B : ℕ → ℕ) (g : ∀ n, IndexCode S (D n) (B n) A ℝ), Tendsto D atTop atTop ∧
      (∀ n, Measurable (g n).send) ∧
      (∀ n, OK (g n)) ∧
      (∀ n, ∀ᵐ x ∂Measure.pi (fun _ : Fin s => Measure.pi (fun _ : Fin (D n) => μ)),
        ∀ i, (g n).decode i ((g n).send x, fun j => x j) = x i) ∧
      Tendsto (fun n => (B n:ℝ)/(D n:ℝ)) atTop (𝓝 ((m:ℝ)*((b:ℝ)/d))) := by
  let D (n : ℕ) := (n+1)*d
  let B (n : ℕ) := 1+(m*(n+1))*b
  have hrep (n : ℕ) : ∃ g : GraphLinearIndexCode S (m*D n) ((m*(n+1))*b), GraphLinearExact g := by
    change ∃ g : GraphLinearIndexCode S (m*((n+1)*d)) ((m*(n+1))*b), GraphLinearExact g
    rw [← mul_assoc]
    exact format_linear_parallel f hf _
  choose g hg using hrep
  refine ⟨D,B,fun n => formatMetadataCode (fun x i k => atlas.tag (x i k))
    (fun mask => formatAtlasMaskCharts atlas mask (m*D n)) (g n),?_,?_,fun n => hOK _ _ _ (g n),?_,?_⟩
  · apply tendsto_atTop_mono (fun n => ?_) tendsto_id
    exact (Nat.le_succ n).trans (Nat.le_mul_of_pos_right _ hd)
  · exact fun n => format_atlas_index_measurable atlas htag hpack (g n)
  · exact fun n => format_atlas_ae_exact atlas μ hm (g n) (hg n)
  · have hε := tendsto_one_div_add_atTop_nhds_zero_nat.mul_const (1/(d:ℝ))
    have hl := hε.const_add ((m:ℝ)*((b:ℝ)/d))
    simp only [zero_mul, add_zero] at hl
    apply hl.congr
    intro n
    have hp : (0:ℝ) < d := by exact_mod_cast hd
    have hn : 0 < (n:ℝ)+1 := by positivity
    dsimp [D,B]
    push_cast
    field_simp
    ring

#print axioms Network.format_linear_parallel

theorem format_atlas_ae_rate {A I : Type} [MeasurableSpace A] [MeasurableSpace I]
    [MeasurableSingletonClass I] [Encodable I] [Nonempty I]
    (atlas : FormatSymbolAtlas A I) (μ : Measure A) [IsProbabilityMeasure μ]
    (htag : Measurable atlas.tag) (hpack : ∀ i, Measurable (atlas.pack i))
    {m d b : ℕ} (hd : 0 < d) (hm : ∀ᵐ x ∂μ, atlas.rank (atlas.tag x) ≤ m)
    (f : GraphLinearIndexCode S d b) (hf : GraphLinearExact f) :
    ∃ (D B : ℕ → ℕ) (g : ∀ n, IndexCode S (D n) (B n) A ℝ), Tendsto D atTop atTop ∧
      (∀ n, Measurable (g n).send) ∧
      (∀ n, ∀ᵐ x ∂Measure.pi (fun _ : Fin s => Measure.pi (fun _ : Fin (D n) => μ)),
        ∀ i, (g n).decode i ((g n).send x, fun j => x j) = x i) ∧
      Tendsto (fun n => (B n:ℝ)/(D n:ℝ)) atTop (𝓝 ((m:ℝ)*((b:ℝ)/d))) := by
  obtain ⟨D,B,g,hD,hg,_,he,hr⟩ := format_atlas_ae_rate_with atlas μ htag hpack hd hm f hf
    (fun {_ _} _ => True) (fun _ _ _ _ => trivial)
  exact ⟨D,B,g,hD,hg,he,hr⟩

#print axioms Network.format_atlas_ae_rate

end Network
