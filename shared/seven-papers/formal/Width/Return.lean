import Mathlib.Dynamics.Ergodic.Conservative
import Mathlib.Basic.Countable.Basic

open Filter Set MeasureTheory
open scoped Function

namespace Width

variable {Ω L : Type*} [MeasurableSpace Ω]

/-- At least m nonoverlapping occurrences of a block of length ell
    fit entirely before time n. -/
def hasDisjointOccurrences (T : Ω → Ω) (D : Set Ω) (ell : ℕ) (z : Ω) : ℕ → ℕ → Prop
  | 0, _ => True
  | m+1, n => ∃ j, j+ell ≤ n ∧ T^[j] z ∈ D ∧ hasDisjointOccurrences T D ell z m j

theorem measurable_hasDisjointOccurrences {T : Ω → Ω} {D : Set Ω} (hT : Measurable T)
    (hD : MeasurableSet D) (ell m n : ℕ) :
    MeasurableSet {z | hasDisjointOccurrences T D ell z m n} := by
  induction m generalizing n with
  | zero => simp [hasDisjointOccurrences]
  | succ m ih =>
    have heq : {z | hasDisjointOccurrences T D ell z (m+1) n} =
        ⋃ j : ℕ, {z | j+ell ≤ n} ∩ ((T^[j]) ⁻¹' D) ∩
          {z | hasDisjointOccurrences T D ell z m j} := by
      ext z
      simp [hasDisjointOccurrences, and_assoc]
    rw [heq]
    refine MeasurableSet.iUnion (fun j => ?_)
    exact ((MeasurableSet.const _).inter (hD.preimage (hT.iterate _))).inter (ih _)

omit [MeasurableSpace Ω] in theorem fits_eventually_of_frequent {T : Ω → Ω} {D : Set Ω} {z : Ω}
    (h : ∃ᶠ j in atTop, T^[j] z ∈ D) (ell m : ℕ) :
    ∃ N, ∀ n ≥ N, hasDisjointOccurrences T D ell z m n := by
  induction m with
  | zero => exact ⟨0,fun _ _ => trivial⟩
  | succ m ih =>
    obtain ⟨N,hN⟩ := ih
    obtain ⟨j,hj,hD⟩ := frequently_atTop.mp h N
    exact ⟨j+ell,fun _ hn => ⟨j,hn,hD,hN j hj⟩⟩

/-- A countable cover of a positive-measure event has a positive piece. -/
theorem positive_piece {J : Type*} [Countable J] (μ : Measure Ω) (E : Set Ω)
    (hE : μ E ≠ 0) (P : J → Set Ω)
    (h : ∀ᵐ z ∂μ.restrict E, ∃ j, z ∈ P j)
    (hm : ∀ j, MeasurableSet (P j)) :
    ∃ j, μ (P j ∩ E) ≠ 0 := by
  by_contra! hnone
  have ha : ∀ j, ∀ᵐ z ∂μ.restrict E, z ∉ P j := by
    intro j
    apply measure_eq_zero_iff_ae_notMem.mp
    rw [Measure.restrict_apply (hm j)]
    exact hnone j
  have hfalse : ∀ᵐ z ∂μ.restrict E, False := by
    filter_upwards [ae_all_iff.mpr ha, h] with z hz hz'
    obtain ⟨j,hj⟩ := hz'
    exact hz j hj
  let : NeBot (ae (μ.restrict E)) := ae_neBot.mpr (fun he => hE (Measure.restrict_eq_zero.mp he))
  exact hfalse.exists.choose_spec

/-- Pick a return of fixed positive length and an exact common word on a
    positive-measure subset. A.e. visits to the distinguished block suffice;
    no uniform gap bound or finite label alphabet is required. -/
theorem fixed_word_return [Countable L] (μ : Measure Ω) [IsFiniteMeasure μ]
    (T : Ω → Ω) (hT : MeasurePreserving T μ μ)
    (lab : Ω → L) [MeasurableSpace L] [MeasurableSingletonClass L] (hlab : Measurable lab)
    (E D : Set Ω) (hE : MeasurableSet E) (hD : MeasurableSet D) (hEpos : μ E ≠ 0)
    (hDfreq : ∀ᵐ z ∂μ.restrict E, ∃ᶠ j in atTop, T^[j] z ∈ D)
    (ell m : ℕ) :
    ∃ (n : ℕ) (w : Fin n → L) (F : Set Ω),
      0 < n ∧ F ⊆ E ∧ MeasurableSet F ∧ μ F ≠ 0 ∧
      ∀ z ∈ F, T^[n] z ∈ E ∧ (∀ j : Fin n, lab (T^[j.val] z) = w j) ∧
        hasDisjointOccurrences T D ell z m n := by
  let P : (Σ n : ℕ, Fin n → L) → Set Ω := fun w =>
    {z | 0 < w.1 ∧ T^[w.1] z ∈ E ∧
      (∀ j : Fin w.1, lab (T^[j.val] z) = w.2 j) ∧ hasDisjointOccurrences T D ell z m w.1}
  have hP (w : Σ n : ℕ, Fin n → L) : MeasurableSet (P w) := by
    have heq : P w = {z : Ω | 0 < w.1} ∩ ((T^[w.1]) ⁻¹' E) ∩
        (⋂ j : Fin w.1, {z | lab (T^[j.val] z) = w.2 j}) ∩
        {z | hasDisjointOccurrences T D ell z m w.1} := by
      ext z
      simp [P, and_assoc]
    rw [heq]
    refine (((MeasurableSet.const _).inter (hE.preimage (hT.measurable.iterate _))).inter ?_).inter
      (measurable_hasDisjointOccurrences hT.measurable hD _ _ _)
    exact MeasurableSet.iInter (fun j => (hlab.comp (hT.measurable.iterate j.val)) measurableSet_eq)
  have he : ∀ᵐ z ∂μ.restrict E, ∃ᶠ n in atTop, T^[n] z ∈ E :=
    (ae_restrict_iff' hE).2 (hT.conservative.ae_mem_imp_frequently_image_mem hE.nullMeasurableSet)
  have hcover : ∀ᵐ z ∂μ.restrict E, ∃ w, z ∈ P w := by
    filter_upwards [he,hDfreq] with z hret hfreq
    obtain ⟨N,hN⟩ := fits_eventually_of_frequent hfreq ell m
    obtain ⟨n,hn,hnret⟩ := frequently_atTop.mp hret (N+1)
    have hnpos : 0 < n := by omega
    exact ⟨⟨n,fun j => lab (T^[j.val] z)⟩,hnpos,hnret,fun _ => rfl,hN n (by omega)⟩
  obtain ⟨⟨n,w⟩,hF⟩ := positive_piece μ E hEpos P hcover hP
  obtain ⟨z,hz⟩ := nonempty_of_measure_ne_zero hF
  exact ⟨n,w,P ⟨n,w⟩ ∩ E,hz.1.1,inter_subset_right,(hP _).inter hE,hF,fun x hx => hx.1.2⟩

end Width


