import Network.FormatMeasure

namespace Network

open Set MeasureTheory
open scoped ENNReal

/-- The recursive test provided by the definable dimension/fiber theorem.
    In each split the exceptional first coordinates and all other fibers
    belong to their corresponding smaller-dimensional classes. -/
def FormatSmall : {n : ℕ} → {X : Fin n → Type u} → [∀ i, MeasurableSpace (X i)] →
    ((i : Fin n) → Set (X i) → Prop) → Set (∀ i, X i) → Prop
  | 0, _, _, _, S => S = ∅
  | n + 1, X, _, P, S =>
    let e := MeasurableEquiv.piFinSuccAbove X (0 : Fin (n + 1))
    MeasurableSet S ∧ ∃ E, MeasurableSet E ∧ P 0 E ∧
      ∀ x ∉ E, FormatSmall (fun i A => P ((0 : Fin (n + 1)).succAbove i) A)
        (Prod.mk x ⁻¹' (e.symm ⁻¹' S))

/-- The recursive submeasure argument of §3.2 for any finite number of independent
    graph laws. A nonzero small-set restriction must charge a small cylinder. -/
theorem format_small_has_cylinder {n : ℕ} {X : Fin n → Type u}
    [∀ i, MeasurableSpace (X i)] (μ : (i : Fin n) → Measure (X i))
    [∀ i, IsProbabilityMeasure (μ i)] (P : (i : Fin n) → Set (X i) → Prop)
    (ν : Measure (∀ i, X i)) (hν : ν ≤ Measure.pi μ) {S : Set (∀ i, X i)}
    (hS : FormatSmall P S) (hpos : ν S ≠ 0) :
    ∃ i A, MeasurableSet A ∧ P i A ∧ ν (S ∩ (Function.eval i ⁻¹' A)) ≠ 0 := by
  induction n with
  | zero =>
    change S = ∅ at hS
    simp [hS] at hpos
  | succ n ih =>
    let i₀ : Fin (n + 1) := 0
    let e := MeasurableEquiv.piFinSuccAbove X i₀
    let ξ := ν.restrict S
    let ν' := ξ.map e
    let η := Measure.pi fun i => μ (i₀.succAbove i)
    let T := e.symm ⁻¹' S
    obtain ⟨hSm, E, hEm, hE, hF⟩ := hS
    have hmap : (Measure.pi μ).map e = (μ i₀).prod η :=
      (measurePreserving_piFinSuccAbove μ i₀).map_eq
    have hν' : ν' ≤ (μ i₀).prod η := by
      rw [← hmap]
      exact Measure.map_mono (Measure.restrict_le_self.trans hν) e.measurable
    have hT : MeasurableSet T := e.symm.measurable hSm
    have hpre : e ⁻¹' T = S := by ext v; simp [T]
    have hpos' : ν' T ≠ 0 := by
      rw [Measure.map_apply e.measurable hT, hpre, Measure.restrict_apply_self]
      exact hpos
    have hξ (A : Set (∀ i, X i)) (hA : MeasurableSet A) : ξ A = ν (S ∩ A) := by
      rw [Measure.restrict_apply hA, inter_comm]
    rcases format_submeasure_fiber (μ i₀) η ν' hν' hT hpos' hEm with hcase | hcase
    · refine ⟨i₀, E, hEm, hE, ?_⟩
      rw [Measure.map_apply e.measurable (measurable_fst hEm)] at hcase
      change ξ (Function.eval i₀ ⁻¹' E) ≠ 0 at hcase
      rwa [hξ _ (measurable_pi_apply i₀ hEm)] at hcase
    · obtain ⟨x, hx, hxpos⟩ := hcase
      let κ := (ν'.restrict T).map Prod.snd
      have hκ : κ ≤ η := by
        calc
          κ ≤ ((μ i₀).prod η).map Prod.snd :=
            Measure.map_mono (Measure.restrict_le_self.trans hν') measurable_snd
          _ = η := by simp
      obtain ⟨j, A, hAm, hA, hposA⟩ := ih (fun j => μ (i₀.succAbove j))
        (fun j => P (i₀.succAbove j)) κ hκ (hF x hx) hxpos
      let V : Set ((j : Fin n) → X (i₀.succAbove j)) := Function.eval j ⁻¹' A
      have hVm : MeasurableSet V := measurable_pi_apply j hAm
      have hκV : κ V ≠ 0 := fun h => hposA (measure_mono_null inter_subset_right h)
      have hNot (h : ν (S ∩ (Function.eval (i₀.succAbove j) ⁻¹' A)) = 0) : False := by
        apply hκV
        rw [Measure.map_apply measurable_snd hVm, Measure.restrict_apply (measurable_snd hVm)]
        apply measure_mono_null inter_subset_left
        rw [Measure.map_apply e.measurable (measurable_snd hVm)]
        exact (hξ _ (measurable_pi_apply (i₀.succAbove j) hAm)).trans h
      exact ⟨i₀.succAbove j, A, hAm, hA, hNot⟩

/-- The product of essentially full laws gives positive mass to the complement
    of every set with a recursive dimension/fiber certificate. -/
theorem format_small_compl {n : ℕ} {X : Fin n → Type u}
    [∀ i, MeasurableSpace (X i)] (μ : (i : Fin n) → Measure (X i))
    [∀ i, IsProbabilityMeasure (μ i)] (P : (i : Fin n) → Set (X i) → Prop)
    (hμ : ∀ i A, P i A → μ i Aᶜ ≠ 0)
    {S : Set (∀ i, X i)} (hS : FormatSmall P S) :
    Measure.pi μ Sᶜ ≠ 0 := by
  induction n with
  | zero =>
    change S = ∅ at hS
    simp [hS]
  | succ n ih =>
    let i₀ : Fin (n + 1) := 0
    let e := MeasurableEquiv.piFinSuccAbove X i₀
    let η := Measure.pi fun i => μ (i₀.succAbove i)
    let T := e.symm ⁻¹' S
    obtain ⟨hSm, E, _, hE, hF⟩ := hS
    have hT : MeasurableSet T := e.symm.measurable hSm
    have ht : (μ i₀).prod η Tᶜ ≠ 0 :=
      format_product_not_concentrated (μ i₀) η hT (hμ i₀ E hE)
        (fun x hx => ih (fun i => μ (i₀.succAbove i)) (fun i => P (i₀.succAbove i))
          (fun i => hμ (i₀.succAbove i)) (hF x hx))
    rw [← (measurePreserving_piFinSuccAbove μ i₀).map_eq,
      Measure.map_apply e.measurable hT.compl] at ht
    have hpre : e ⁻¹' Tᶜ = Sᶜ := by ext v; simp [T]
    rwa [hpre] at ht

#print axioms Network.format_small_has_cylinder
#print axioms Network.format_small_compl

end Network
