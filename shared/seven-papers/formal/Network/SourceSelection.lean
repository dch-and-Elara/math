import Network.OuterBooks
import Mathlib.MeasureTheory.Integral.Average

namespace Network.Source
open MeasureTheory
open scoped ENNReal

/-- A conditional cost can be made no larger than the unconditional
    average by a deterministic choice of offset. -/
def Selects {X : Type} [MeasurableSpace X] (μ ν : Measure X) (F : X → X → X) : Prop :=
  ∀ g : X → ℝ≥0∞, Measurable g → ∃ z, (∫⁻ x, g (F z x) ∂ν) ≤ ∫⁻ x, g x ∂μ

private theorem pi_cons_integral {s : ℕ} {X : Fin (s+1) → Type}
    [∀ i, MeasurableSpace (X i)] (ν : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (ν i)]
    (g : (∀ i, X i) → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ x, g x ∂Measure.pi ν) =
      ∫⁻ z, ∫⁻ w, g (Fin.cons z w) ∂Measure.pi (fun i : Fin s => ν i.succ) ∂ν 0 := by
  let e := (MeasurableEquiv.piFinSuccAbove X 0).symm
  have h := (measurePreserving_piFinSuccAbove ν 0).symm
  rw [h.lintegral_map_equiv g]
  rw [lintegral_prod (fun x => g (e x)) (hg.comp e.measurable).aemeasurable]
  unfold e
  simp_rw [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Fin.insertNth_zero]
  simp only [Fin.zero_succAbove]
  rfl

private theorem measurable_cons_cost {s : ℕ} {X : Fin (s+1) → Type}
    [∀ i, MeasurableSpace (X i)] {g : (∀ i, X i) → ℝ≥0∞} (hg : Measurable g) :
    Measurable (fun p : X 0 × (∀ i : Fin s, X i.succ) => g (Fin.cons p.1 p.2)) := by
  apply hg.comp
  apply Measurable.of_eval
  intro i
  cases i using Fin.cases with
  | zero => simp only [Fin.cons_zero]; exact measurable_fst
  | succ i => simp only [Fin.cons_succ]; exact (measurable_pi_apply i).comp measurable_snd

theorem select_pi {s : ℕ} {X : Fin s → Type} [∀ i, MeasurableSpace (X i)]
    (μ ν : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)]
    (F : ∀ i, X i → X i → X i) (hF : ∀ i z, Measurable (F i z))
    (h : ∀ i, Selects (μ i) (ν i) (F i)) :
    Selects (Measure.pi μ) (Measure.pi ν) (fun z x i => F i (z i) (x i)) := by
  induction s with
  | zero =>
    intro g hg
    refine ⟨fun i => Fin.elim0 i,?_⟩
    have he : g = fun _ => g (fun i => Fin.elim0 i) := funext fun x => congrArg g (Subsingleton.elim _ _)
    conv_lhs => rw [he]
    conv_rhs => rw [he]
    simp
  | succ s ih =>
    intro g hg
    let μ' := fun i : Fin s => μ i.succ
    let ν' := fun i : Fin s => ν i.succ
    let Y := (i : Fin s) → X i.succ
    let G (p : X 0 × Y) := g (Fin.cons p.1 p.2)
    have hG : Measurable G := measurable_cons_cost hg
    obtain ⟨a,ha⟩ := h 0 _ (hG.lintegral_prod_right' (ν := Measure.pi μ'))
    let H (p : Y × X 0) := G (F 0 a p.2,p.1)
    have hH : Measurable H := hG.comp (((hF 0 a).comp measurable_snd).prodMk measurable_fst)
    obtain ⟨b,hb⟩ := ih μ' ν' (fun i => F i.succ) (fun i => hF i.succ)
      (fun i => h i.succ) _ (hH.lintegral_prod_right' (ν := ν 0))
    let z : (i : Fin (s+1)) → X i := Fin.cons a b
    let W (x : Y) := fun i : Fin s => F i.succ (b i) (x i)
    have hW : Measurable W := Measurable.of_eval fun i => (hF i.succ _).comp (measurable_pi_apply i)
    refine ⟨z,?_⟩
    have hg' : Measurable (fun x : (i : Fin (s+1)) → X i => g (fun i => F i (z i) (x i))) :=
      hg.comp (Measurable.of_eval fun i => (hF i _).comp (measurable_pi_apply i))
    rw [pi_cons_integral ν _ hg',pi_cons_integral μ _ hg]
    have he (x : X 0) (y : Y) :
        (fun i : Fin (s+1) => F i (z i) (Fin.cons x y i)) = Fin.cons (F 0 a x) (W y) := by
      funext i; cases i using Fin.cases <;> simp [z,W]
    simp_rw [he]
    apply le_trans _ ha
    have hH' : Measurable (fun p : Y × X 0 => H (W p.1,p.2)) :=
      hH.comp ((hW.comp measurable_fst).prodMk measurable_snd)
    rw [lintegral_lintegral_swap (f := fun y x => H (W y,x)) hH'.aemeasurable,
      lintegral_lintegral_swap (f := fun y x => H (y,x)) hH.aemeasurable] at hb
    exact hb

variable {μ ν τ : Measure ℝ} [IsProbabilityMeasure ν] [IsProbabilityMeasure τ]

theorem select_translate {r : ℝ}
    (h : (τ.prod ν).map (fun p => p.1 + r*p.2) = μ) :
    Selects μ ν (fun z x => z + r*x) := by
  intro g hg
  have hf : Measurable (fun p : ℝ × ℝ => p.1 + r*p.2) := by fun_prop
  rw [← h,lintegral_map hg hf,lintegral_prod (fun p : ℝ × ℝ => g (p.1 + r*p.2)) (hg.comp hf).aemeasurable]
  exact exists_le_lintegral (Measurable.aemeasurable ((hg.comp hf).lintegral_prod_right' (ν := ν)))

#print axioms Network.Source.select_pi
#print axioms Network.Source.select_translate
end Network.Source
