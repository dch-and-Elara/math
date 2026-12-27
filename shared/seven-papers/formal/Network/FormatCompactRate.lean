import Network.FormatTheoremOne

namespace Network

open Set Filter MeasureTheory
open scoped _root_.Topology ENNReal NNReal

variable {s d b : ℕ} {S : SideInfo s}

def FormatEncoderBoundOn (K : Set ℝ) (f : IndexCode S d b ℝ ℝ) (R : ℝ) : Prop :=
  ∀ x : Fin s → Block d, (∀ i k, x i k ∈ K) → ∀ k, |f.send x k| ≤ R

def FormatIndexRMSLimitsOn (S : SideInfo s) (K : Set ℝ) (μ : Measure ℝ) : Set ℝ :=
  {r | ∃ (R : ℝ) (L : NNReal) (d b : ℕ → ℕ) (f : ∀ j, IndexCode S (d j) (b j) ℝ ℝ),
    0 ≤ R ∧ (∀ j, 0 < d j) ∧ Tendsto d atTop atTop ∧
    (∀ j, Measurable (f j).send ∧ FormatEncoderBoundOn K (f j) R ∧ DecoderGains (f j) L) ∧
    Tendsto (fun j => formatIndexMSE S μ (f j)) atTop (𝓝 0) ∧
    Tendsto (fun j => (b j : ℝ)/d j) atTop (𝓝 r)}

private def formatReparamCode (g h : ℝ → ℝ) (f : IndexCode S d b ℝ ℝ) :
    IndexCode S d b ℝ ℝ :=
  ⟨fun x => f.send (fun i k => g (x i k)),
    fun i z k => h (f.decode i (z.1, fun j k => g (z.2 j k)) k)⟩

private theorem format_lipschitz_tuple {X : Type*} [PseudoMetricSpace X] {ι : Type*} [Fintype ι]
    {Y : ι → Type*} [∀ i, PseudoMetricSpace (Y i)] {L : NNReal}
    {f : ∀ i, X → Y i} (h : ∀ i, LipschitzWith L (f i)) : LipschitzWith L (fun x i => f i x) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  exact (dist_pi_le_iff (by positivity)).mpr fun i => (h i).dist_le_mul x y

private theorem format_reparam_gains {g h : ℝ → ℝ} {G H L : NNReal}
    (hg : LipschitzWith G g) (hh : LipschitzWith H h) (f : IndexCode S d b ℝ ℝ)
    (hf : DecoderGains f L) : DecoderGains (formatReparamCode g h f) (H*L*max 1 G) := by
  intro i
  have hpost : LipschitzWith H (fun (v : Block d) k => h (v k)) := by
    apply format_lipschitz_tuple
    intro k
    simpa only [mul_one,Function.comp_def] using (hh.comp (LipschitzWith.eval (α := fun _ : Fin d => ℝ) k))
  have hraw : LipschitzWith G (fun (v : Block d) k => g (v k)) := by
    apply format_lipschitz_tuple
    intro k
    simpa only [mul_one,Function.comp_def] using (hg.comp (LipschitzWith.eval (α := fun _ : Fin d => ℝ) k))
  have hside : LipschitzWith G (fun (v : (j : S i) → Block d) j k => g (v j k)) := by
    apply format_lipschitz_tuple
    intro j
    simpa only [mul_one,Function.comp_def] using (hraw.comp (LipschitzWith.eval (α := fun _ : S i => Block d) j))
  have hside' : LipschitzWith G (fun (v : Block b × ((j : S i) → Block d)) j k => g (v.2 j k)) := by
    simpa only [mul_one,Function.comp_def] using hside.comp LipschitzWith.prod_snd
  have hpre : LipschitzWith (max 1 G) (fun (v : Block b × ((j : S i) → Block d)) =>
      (v.1, fun j k => g (v.2 j k))) :=
    LipschitzWith.prod_fst.prodMk hside'
  exact hpost.comp ((hf i).comp hpre) |>.weaken (by rw [mul_assoc])

private theorem format_reparam_MSE (μ : Measure ℝ) [IsProbabilityMeasure μ] {g h : ℝ → ℝ} (hg : Measurable g)
    (hh : Measurable h) (hgh : Function.LeftInverse g h) {c : ℝ}
    (hc : ∀ x y, h x - h y = c*(x-y)) (f : IndexCode S d b ℝ ℝ)
    (hm : Measurable f.send) {L : NNReal} (hL : DecoderGains f L) :
    formatIndexMSE S (μ.map h) (formatReparamCode g h f) =
    ENNReal.ofReal (c^2) * formatIndexMSE S μ f := by
  let e (x : Fin s → Block d) := fun i k => h (x i k)
  have he : Measurable e := Measurable.of_eval fun i => Measurable.of_eval fun k =>
    hh.comp ((measurable_pi_apply k).comp (measurable_pi_apply i))
  have hmap : iidSource (μ.map h) (fun _ : Fin s => d) = (iidSource μ (fun _ : Fin s => d)).map e := by
    unfold iidSource
    rw [show e = (fun x i => (fun (v : Block d) k => h (v k)) (x i)) by rfl]
    rw [Measure.pi_map_pi (f := fun (_ : Fin s) (v : Block d) k => h (v k))
      (fun _ => (Measurable.of_eval fun k => hh.comp (measurable_pi_apply k)).aemeasurable)]
    congr 1
    funext i
    exact (Measure.pi_map_pi (fun _ => hh.aemeasurable)).symm
  let q (x : Fin s → Block d) (i : Fin s) (k : Fin d) :=
    ENNReal.ofReal ((f.decode i (f.send x, fun j => x j) k - x i k)^2)
  have hq (i : Fin s) (k : Fin d) : Measurable (fun x => q x i k) :=
    ((((measurable_pi_apply k).comp ((hL i).continuous.measurable.comp
      (hm.prodMk (Measurable.of_eval fun j : S i => measurable_pi_apply j.val)))).sub
        ((measurable_pi_apply k).comp (measurable_pi_apply i))).pow_const 2).ennreal_ofReal
  have hmr : Measurable (formatReparamCode g h f).send := hm.comp
    (Measurable.of_eval fun i => Measurable.of_eval fun k => hg.comp ((measurable_pi_apply k).comp (measurable_pi_apply i)))
  have hdr (i : Fin s) (k : Fin d) : Measurable (fun x : Fin s → Block d =>
      (formatReparamCode g h f).decode i ((formatReparamCode g h f).send x,fun j => x j) k) := by
    have he' : Measurable (fun x : Fin s → Block d => fun (j : S i) k => g (x j k)) :=
      Measurable.of_eval fun j => Measurable.of_eval fun k => hg.comp
        ((measurable_pi_apply k).comp (measurable_pi_apply j.val))
    exact hh.comp ((measurable_pi_apply k).comp ((hL i).continuous.measurable.comp (hmr.prodMk he')))
  unfold formatIndexMSE
  rw [hmap, lintegral_map _ he, ← lintegral_const_mul]
  · apply lintegral_congr
    intro x
    have hgi (y : ℝ) : g (h y) = y := hgh y
    simp only [e, formatReparamCode, hgi, hc, mul_pow, ENNReal.ofReal_mul (sq_nonneg c),
      ← Finset.mul_sum, mul_left_comm]
  · exact measurable_const.mul (Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun k _ => hq i k)
  · exact measurable_const.mul (Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun k _ =>
      (((hdr i k).sub ((measurable_pi_apply k).comp (measurable_pi_apply i))).pow_const 2).ennreal_ofReal)

/-- Fixed affine changes of coordinates preserve bounded ranges, a finite
    uniform decoder gain, and vanishing MSE at the same physical widths. -/
theorem format_reparam_limits (K : Set ℝ) (μ : Measure ℝ) [IsProbabilityMeasure μ] {g h : ℝ → ℝ}
    {G H : NNReal} (hg : LipschitzWith G g) (hh : LipschitzWith H h)
    (hgh : Function.LeftInverse g h) {c : ℝ} (hc : ∀ x y, h x-h y = c*(x-y)) :
    FormatIndexRMSLimitsOn S K μ ⊆ FormatIndexRMSLimitsOn S (h '' K) (μ.map h) := by
  rintro ρ ⟨R,L,d,b,f,hR,hd,hD,hf,he,hr⟩
  refine ⟨R,H*L*max 1 G,d,b,fun k => formatReparamCode g h (f k),hR,hd,hD,?_,?_,hr⟩
  · intro k
    refine ⟨(hf k).1.comp (Measurable.of_eval fun i => Measurable.of_eval fun j => hg.continuous.measurable.comp
      ((measurable_pi_apply j).comp (measurable_pi_apply i))), ?_, format_reparam_gains hg hh _ (hf k).2.2⟩
    intro x hx i
    apply (hf k).2.1 (fun j l => g (x j l)) _ i
    intro j l
    obtain ⟨y,hy,hxy⟩ := hx j l
    rwa [← hxy, hgh]
  · have hc' : ENNReal.ofReal (c^2) ≠ ∞ := ENNReal.ofReal_ne_top
    have ht := ENNReal.Tendsto.mul (tendsto_const_nhds (x := ENNReal.ofReal (c^2)))
      (Or.inr (by simp : (0:ℝ≥0∞) ≠ ∞)) he (Or.inr hc')
    rw [mul_zero] at ht
    apply ht.congr
    intro k
    exact (format_reparam_MSE μ hg.continuous.measurable hh.continuous.measurable hgh hc _ (hf k).1 (hf k).2.2).symm

#print axioms Network.format_reparam_limits

private theorem format_lipschitz_affine (l : ℝ) (w : NNReal) :
    LipschitzWith w (fun x : ℝ => l+(w:ℝ)*x) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [Real.dist_eq]
  rw [show l+(w:ℝ)*x - (l+(w:ℝ)*y) = (w:ℝ)*(x-y) by ring, abs_mul, abs_of_nonneg w.coe_nonneg]

/-- Rate transport to an arbitrary nondegenerate compact interval. The
    information dimension in this statement is evaluated on the normalized
    law. `μ.map` is the actual translated and scaled raw input law. -/
theorem format_affine_RMS_rate (S : SideInfo s) (hs : 0 < s)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Icc (0:ℝ) 1)ᶜ = 0)
    (l : ℝ) (w : NNReal) (hw : 0 < w) :
    closure (FormatIndexRMSLimitsOn S (Icc l (l+(w:ℝ))) (μ.map fun x => l+(w:ℝ)*x)) =
      Ici (formatUpperInfoDimension μ * formatBinaryInf S) := by
  let h (x : ℝ) := l+(w:ℝ)*x
  let g (x : ℝ) := -(l/(w:ℝ)) + ((w⁻¹:NNReal):ℝ)*x
  have hw' : 0 < (w:ℝ) := by exact_mod_cast hw
  have hh : LipschitzWith w h := format_lipschitz_affine l w
  have hg : LipschitzWith w⁻¹ g := format_lipschitz_affine _ _
  have hgh : Function.LeftInverse g h := by
    intro x
    dsimp [g,h]
    field_simp
    ring
  have hhg : Function.LeftInverse h g := by
    intro x
    dsimp [g,h]
    field_simp
    ring
  have he : h '' Icc (0:ℝ) 1 = Icc l (l+(w:ℝ)) := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      have h₁ := mul_nonneg hw'.le hx.1
      have h₂ := mul_le_of_le_one_right hw'.le hx.2
      exact ⟨by dsimp [h]; linarith, by dsimp [h]; linarith⟩
    · intro hy
      refine ⟨(y-l)/(w:ℝ),⟨div_nonneg (sub_nonneg.mpr hy.1) hw'.le, ?_⟩,?_⟩
      · apply (div_le_iff₀ hw').mpr
        linarith only [hy.2]
      · dsimp [h]
        field_simp
        ring
  have hmap : (μ.map h).map g = μ := by
    rw [Measure.map_map hg.continuous.measurable hh.continuous.measurable, hgh.id, Measure.map_id]
  have hpreimage : g '' Icc l (l+(w:ℝ)) = Icc (0:ℝ) 1 := by
    rw [← he, image_image]
    change (g ∘ h) '' Icc (0:ℝ) 1 = Icc (0:ℝ) 1
    rw [hgh.id, image_id]
  have : IsProbabilityMeasure (μ.map h) := ⟨by
    rw [Measure.map_apply hh.continuous.measurable MeasurableSet.univ]
    simp⟩
  have hfor := format_reparam_limits (S := S) (Icc (0:ℝ) 1) μ hg hh hgh
    (c := (w:ℝ)) (fun x y => by dsimp [h]; ring)
  have hback := format_reparam_limits (S := S) (Icc l (l+(w:ℝ))) (μ.map h) hh hg hhg
    (c := ((w⁻¹:NNReal):ℝ)) (fun x y => by dsimp [g]; ring)
  rw [he] at hfor
  rw [hpreimage,hmap] at hback
  rw [← (le_antisymm hfor hback : _ = _)]
  exact format_RMS_rate S hs μ hμ

#print axioms Network.format_affine_RMS_rate

end Network
