import Network.TypicalWords
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

namespace Network

open MeasureTheory Finset
open scoped ENNReal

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

/-- Replace one group at a time by its finite codebook. The next selection
    sees the average cost over all earlier messages, never a realized message.
    Thus each resulting source encoder is a separate function. -/
theorem product_selection {s : ℕ} {X Y : Fin s → Type}
    [∀ i, MeasurableSpace (X i)] [∀ i, Fintype (Y i)]
    (ν : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (ν i)]
    (P : ∀ i, (Y i → X i) → Prop)
    (hsel : ∀ i, ∀ g : X i → ℝ≥0∞, Measurable g →
      ∃ e, P i e ∧ ∀ u, g (e u) ≤ 2 * ∫⁻ z, g z ∂ν i)
    (g : (∀ i, X i) → ℝ≥0∞) (hg : Measurable g) :
    ∃ E : ∀ i, Y i → X i, (∀ i, P i (E i)) ∧
      (∑ y : ∀ i, Y i, g (fun i => E i (y i))) ≤
        (Fintype.card (∀ i, Y i) : ℝ≥0∞) * 2^s * ∫⁻ x, g x ∂Measure.pi ν := by
  induction s with
  | zero =>
    let E : ∀ i, Y i → X i := fun i => Fin.elim0 i
    let z : ∀ i, X i := fun i => isEmptyElim i
    refine ⟨E,fun i => Fin.elim0 i,?_⟩
    rw [Measure.pi_of_empty ν, lintegral_dirac' _ hg]
    have he (y : ∀ i, Y i) : (fun i => E i (y i)) = z := Subsingleton.elim _ _
    simp only [he, sum_const, card_univ, nsmul_eq_mul, pow_zero, mul_one]
    exact le_of_eq (congrArg (fun x => (Fintype.card (∀ i, Y i) : ℝ≥0∞) * g x) (Subsingleton.elim _ _))
  | succ s ih =>
    let W := ∀ i : Fin s, X i.succ
    let μ := Measure.pi (fun i : Fin s => ν i.succ)
    let H (z : X 0) (w : W) := g (Fin.cons z w)
    have hH : Measurable (Function.uncurry H) := measurable_cons_cost hg
    obtain ⟨e,he,hcost⟩ := hsel 0 (fun z => ∫⁻ w, H z w ∂μ) hH.lintegral_prod_right'
    have hm (u : Y 0) : Measurable (H (e u)) :=
      hH.comp (measurable_const.prodMk measurable_id)
    let F (w : W) := ∑ u, H (e u) w
    obtain ⟨E,hE,hrest⟩ := ih (fun i => ν i.succ) (fun i => P i.succ) (fun i => hsel i.succ)
      F (Finset.measurable_sum _ (fun u _ => hm u))
    let code : ∀ i, Y i → X i := Fin.cons e E
    refine ⟨code,?_,?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => simpa only [code,Fin.cons_zero] using he
      | succ i => simpa only [code,Fin.cons_succ] using hE i
    have hF : (∫⁻ w, F w ∂μ) ≤ (Fintype.card (Y 0) : ℝ≥0∞) * (2 * ∫⁻ x, g x ∂Measure.pi ν) := by
      rw [pi_cons_integral ν g hg, ← card_univ, ← nsmul_eq_mul, ← sum_const]
      unfold F
      rw [lintegral_finsetSum _ (fun u _ => hm u)]
      exact sum_le_sum fun u _ => hcost u
    let U := ∀ i : Fin s, Y i.succ
    have heq (u : Y 0) (y : U) :
        (fun i => code i (Fin.cons u y i)) = Fin.cons (e u) (fun i => E i (y i)) := by
      funext i
      cases i using Fin.cases <;> simp [code]
    rw [← (Fin.consEquiv Y).sum_comp, Fintype.sum_prod_type, sum_comm,
      ← Fintype.card_congr (Fin.consEquiv Y), Fintype.card_prod, Nat.cast_mul, pow_succ]
    simp only [Fin.consEquiv_apply, heq]
    refine hrest.trans ((mul_le_mul_right hF _).trans_eq ?_)
    ac_rfl

theorem large_low_cost {X : Type} [MeasurableSpace X] (ν : Measure X)
    [IsProbabilityMeasure ν] (g : X → ℝ≥0∞) (hg : Measurable g) :
    (1/2 : ℝ) ≤ ν.real {x | g x ≤ 2 * ∫⁻ z, g z ∂ν} := by
  let I := ∫⁻ z, g z ∂ν
  change (1/2 : ℝ) ≤ ν.real {x | g x ≤ 2*I}
  by_cases htop : I = ⊤
  · simp [htop]; norm_num
  by_cases hz : I = 0
  · have ha := (lintegral_eq_zero_iff hg).mp hz
    have h : {x | g x ≤ 2*I} =ᵐ[ν] Set.univ := by
      filter_upwards [ha] with x hx
      simp [hx]
    rw [measureReal_congr h, probReal_univ]
    norm_num
  have hpos := ENNReal.toReal_pos hz htop
  have h := ENNReal.toReal_mono htop (mul_meas_ge_le_lintegral (μ := ν) hg (2*I))
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofNat] at h
  have hm : ν.real {x | 2*I ≤ g x} ≤ 1/2 := by
    rw [measureReal_def]
    apply le_of_mul_le_mul_left _ hpos
    change 2*I.toReal*(ν {x | 2*I ≤ g x}).toReal ≤ I.toReal at h
    linarith
  have hb := measureReal_add_measureReal_compl (μ := ν)
    (measurableSet_le hg (measurable_const (a := 2*I)))
  have hsub : {x | g x ≤ 2*I}ᶜ ⊆ {x | 2*I ≤ g x} := fun x hx => le_of_not_ge (show ¬ g x ≤ 2*I from hx)
  rw [probReal_univ] at hb
  linarith [(measureReal_mono hsub (measure_ne_top ν _)).trans hm]

#print axioms Network.product_selection

end Network
