import Network.SourceCoupling
import Network.SourceSelection

namespace Network.Source
open Set MeasureTheory
open scoped ENNReal

private theorem pi_pair {I : Type*} [Fintype I] {X Y : I → Type*}
    [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSpace (Y i)]
    (ξ : ∀ i, Measure (X i)) (ζ : ∀ i, Measure (Y i))
    [∀ i, IsProbabilityMeasure (ξ i)] [∀ i, IsProbabilityMeasure (ζ i)] :
    MeasurePreserving (fun p : ((i : I) → X i) × ((i : I) → Y i) => fun i => (p.1 i,p.2 i))
      ((Measure.pi ξ).prod (Measure.pi ζ)) (Measure.pi fun i => (ξ i).prod (ζ i)) := by
  classical
  let F (p : ((i : I) → X i) × ((i : I) → Y i)) (i : I) := (p.1 i,p.2 i)
  have hF : Measurable F := Measurable.of_eval fun i =>
    ((measurable_pi_apply i).comp measurable_fst).prodMk ((measurable_pi_apply i).comp measurable_snd)
  refine ⟨hF,?_⟩
  symm
  apply Measure.pi_eq_generateFrom (C := fun i => image2 (· ×ˢ ·)
    {a : Set (X i) | MeasurableSet a} {b : Set (Y i) | MeasurableSet b})
  · intro i
    exact generateFrom_prod
  · intro i
    exact isPiSystem_prod
  · intro i
    exact ⟨fun _ => univ,fun _ => ⟨univ,MeasurableSet.univ,univ,MeasurableSet.univ,by simp⟩,
      fun _ => measure_lt_top _ _, (iUnion_const univ : (⋃ _ : ℕ, (univ : Set (X i × Y i))) = univ)⟩
  · intro T hT
    choose A hA B hB hAB using hT
    have he : F ⁻¹' pi univ T = pi univ A ×ˢ pi univ B := by
      ext p
      simp only [mem_preimage, mem_pi,mem_univ,true_implies,← hAB,mem_prod,F]
      exact forall_and
    rw [Measure.map_apply hF (MeasurableSet.univ_pi fun i => hAB i ▸ (hA i).prod (hB i)),he,
      Measure.prod_prod,Measure.pi_pi,Measure.pi_pi,← Finset.prod_mul_distrib]
    simp_rw [← hAB,Measure.prod_prod]

variable {s : ℕ} {d : Fin s → ℕ} {Z : Type*} [MeasurableSpace Z]
  {ρ : Measure Z} [IsProbabilityMeasure ρ] {ν μ : Measure ℝ} [IsProbabilityMeasure ν]
  [IsProbabilityMeasure μ]

abbrev ContextVector (Z : Type*) (d : Fin s → ℕ) := (i : Fin s) → Fin (d i) → Z

noncomputable def iidContext (ρ : Measure Z) (d : Fin s → ℕ) : Measure (ContextVector Z d) :=
  Measure.pi fun i => Measure.pi fun _ : Fin (d i) => ρ

instance : IsProbabilityMeasure (iidContext ρ d) := by unfold iidContext; infer_instance

theorem iidContext_eval (i : Fin s) (j : Fin (d i)) :
    MeasurePreserving (fun z : ContextVector Z d => z i j) (iidContext ρ d) ρ :=
  (measurePreserving_eval (fun _ : Fin (d i) => ρ) j).comp
    (measurePreserving_eval (fun k : Fin s => Measure.pi fun _ : Fin (d k) => ρ) i)

theorem iidContext_draw {F : Z × ℝ → ℝ} (hF : MeasurePreserving F (ρ.prod ν) μ) :
    MeasurePreserving (fun p : ContextVector Z d × Source d => fun i j => F (p.1 i j,p.2 i j))
      ((iidContext ρ d).prod (iidSource ν d)) (iidSource μ d) := by
  let M (i : Fin s) := Measure.pi fun _ : Fin (d i) => ρ
  let U (i : Fin s) := Measure.pi fun _ : Fin (d i) => ν
  have h := pi_pair M U
  have H (i : Fin s) := (measurePreserving_pi (fun _ : Fin (d i) => ρ.prod ν)
    (fun _ => μ) (fun _ => hF)).comp (pi_pair (fun _ : Fin (d i) => ρ) (fun _ => ν))
  exact (measurePreserving_pi (fun i => (M i).prod (U i))
    (fun i => Measure.pi fun _ : Fin (d i) => μ) H).comp h

/-- A single frozen context vector controls the sum of lost coordinates and reconstruction cost. -/
theorem select_context_vector {F : Z × ℝ → ℝ} (hF : MeasurePreserving F (ρ.prod ν) μ)
    (bad : ContextVector Z d → ℝ≥0∞) (hb : Measurable bad)
    (loss : Source d → ℝ≥0∞) (hl : Measurable loss) :
    ∃ z : ContextVector Z d, bad z +
        (∫⁻ x, loss (fun i j => F (z i j,x i j)) ∂iidSource ν d) ≤
      (∫⁻ z, bad z ∂iidContext ρ d) + ∫⁻ x, loss x ∂iidSource μ d := by
  let A := iidContext ρ d
  let B := iidSource ν d
  have hf := iidContext_draw (d := d) hF
  let cost (p : ContextVector Z d × Source d) := loss (fun i j => F (p.1 i j,p.2 i j))
  have hc : Measurable cost := hl.comp hf.measurable
  have he : (∫⁻ z, ∫⁻ x, cost (z,x) ∂B ∂A) = ∫⁻ x, loss x ∂iidSource μ d := by
    rw [← lintegral_prod cost hc.aemeasurable,← hf.map_eq,lintegral_map hl hf.measurable]
  have hm : Measurable (fun z => bad z + ∫⁻ x, cost (z,x) ∂B) :=
    hb.add (hc.lintegral_prod_right' (ν := B))
  obtain ⟨z,hz⟩ := exists_le_lintegral hm.aemeasurable (μ := A)
  rw [lintegral_add_left hb,he] at hz
  exact ⟨z,hz⟩

#print axioms Network.Source.select_context_vector
end Network.Source
