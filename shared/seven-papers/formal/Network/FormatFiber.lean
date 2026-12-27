import Network.FormatTransfer

namespace Network

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal

variable {s : ℕ} {X : Fin s → Type*} [∀ i, MeasurableSpace (X i)]

/-- Dimension/fiber data on Cartesian products of real coordinate spaces.
    Dimension is integer-valued, with the empty set below dimension zero.
    The fiber inequality is used only for a nonempty base and r ≥ 0. -/
structure FormatFiberTheory (X : Fin s → Type*) [∀ i, MeasurableSpace (X i)] where
  localDef : (i : Fin s) → Set (X i) → Prop
  localDim : (i : Fin s) → Set (X i) → ℤ
  productDef : {k : ℕ} → (j : Fin k → Fin s) → Set ((i : Fin k) → X (j i)) → Prop
  productDim : {k : ℕ} → (j : Fin k → Fin s) → Set ((i : Fin k) → X (j i)) → ℤ
  productMeasurable : ∀ {k} {j : Fin k → Fin s} {A}, productDef j A → MeasurableSet A
  localMeasurable : ∀ {i A}, localDef i A → MeasurableSet A
  nonemptyDim : ∀ {k} {j : Fin k → Fin s} {A}, productDef j A → A.Nonempty → 0 ≤ productDim j A
  emptyDim : ∀ {k} (j : Fin k → Fin s), productDim j ∅ < 0
  localEmptyDim : ∀ i, localDim i ∅ < 0
  fibers : ∀ {k} {j : Fin (k+1) → Fin s} {A}, productDef j A →
    ∀ x, productDef (j ∘ (0 : Fin (k+1)).succAbove)
      (Prod.mk x ⁻¹' ((MeasurableEquiv.piFinSuccAbove (fun i => X (j i)) 0).symm ⁻¹' A))
  threshold : ∀ {k} {j : Fin (k+1) → Fin s} {A}, productDef j A → ∀ r : ℤ,
    let B := {x | r ≤ productDim (j ∘ (0 : Fin (k+1)).succAbove)
      (Prod.mk x ⁻¹' ((MeasurableEquiv.piFinSuccAbove (fun i => X (j i)) 0).symm ⁻¹' A))}
    localDef (j 0) B ∧ (0 ≤ r → B.Nonempty → localDim (j 0) B + r ≤ productDim j A)

/-- A dimension drop in a rectangle produces the recursive cylinder
    certificate by applying the dimension/fiber inequality at each split. -/
theorem format_small_of_dimension (T : FormatFiberTheory X)
    (C : (i : Fin s) → Set (X i)) (r : Fin s → ℕ)
    {k : ℕ} (j : Fin k → Fin s) {A : Set ((i : Fin k) → X (j i))}
    (hA : T.productDef j A) (hsub : A ⊆ univ.pi fun i => C (j i))
    (hd : T.productDim j A < ∑ i, (r (j i) : ℤ)) :
    FormatSmall (fun i E => E ⊆ C (j i) ∧ T.localDef (j i) E ∧ T.localDim (j i) E < r (j i)) A := by
  induction k with
  | zero =>
    change A = ∅
    by_contra! hn
    have hh := T.nonemptyDim hA hn
    simp only [Finset.univ_eq_empty, Finset.sum_empty, not_lt.mpr hh] at hd
  | succ k ih =>
    let i₀ : Fin (k+1) := 0
    let j' := j ∘ i₀.succAbove
    let e := MeasurableEquiv.piFinSuccAbove (fun i => X (j i)) i₀
    let F (x : X (j i₀)) := Prod.mk x ⁻¹' (e.symm ⁻¹' A)
    let q : ℤ := ∑ i, (r (j' i) : ℤ)
    have hq : 0 ≤ q := Finset.sum_nonneg fun _ _ => by positivity
    let E := {x | q ≤ T.productDim j' (F x)}
    obtain ⟨hEm, hEd⟩ := T.threshold hA q
    change T.localDef (j i₀) E at hEm
    have hF (x) (y) (hy : y ∈ F x) : (e.symm (x,y)) ∈ A := hy
    have hfst (x) (y) : (e.symm (x,y)) i₀ = x := by simp [e]
    have hsnd (x) (y) (i) : (e.symm (x,y)) (i₀.succAbove i) = y i := by simp [e]
    have hEsub : E ⊆ C (j i₀) := by
      intro x hx
      have hne : (F x).Nonempty := by
        by_contra! hne
        change q ≤ T.productDim j' (F x) at hx
        rw [hne] at hx
        exact (T.emptyDim j').not_ge (hq.trans hx)
      obtain ⟨y,hy⟩ := hne
      have h := hsub (hF x y hy) i₀ (mem_univ i₀)
      simpa only [hfst] using h
    have htail (x : X (j i₀)) : F x ⊆ univ.pi fun i => C (j' i) := by
      intro y hy i _
      have h := hsub (hF x y hy) (i₀.succAbove i) (mem_univ _)
      simpa only [j', Function.comp_apply, hsnd] using h
    rw [Fin.sum_univ_succ] at hd
    change T.productDim j A < (r (j i₀) : ℤ) + q at hd
    have hsmall : T.localDim (j i₀) E < r (j i₀) := by
      by_cases hE : E.Nonempty
      · linarith only [hEd hq hE, hd]
      · rw [not_nonempty_iff_eq_empty.mp hE]
        exact (T.localEmptyDim (j i₀)).trans_le (by positivity)
    refine ⟨T.productMeasurable hA, E, T.localMeasurable hEm, ⟨hEsub,hEm,hsmall⟩, ?_⟩
    intro x hx
    exact ih j' (T.fibers hA x) (htail x) (lt_of_not_ge hx)

theorem format_small_mono {k : ℕ} {Y : Fin k → Type*} [∀ i, MeasurableSpace (Y i)]
    {P Q : (i : Fin k) → Set (Y i) → Prop} (h : ∀ i E, P i E → Q i E)
    {A : Set ((i : Fin k) → Y i)} (hA : FormatSmall P A) : FormatSmall Q A := by
  induction k with
  | zero => exact hA
  | succ k ih =>
    obtain ⟨hm, E, hEm, hE, hf⟩ := hA
    exact ⟨hm, E, hEm, h _ _ hE, fun x hx => ih (fun i => h ((0 : Fin (k+1)).succAbove i)) (hf x hx)⟩

#print axioms Network.format_small_of_dimension


end Network
