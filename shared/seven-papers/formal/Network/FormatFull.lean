import Network.FormatInterior
import Mathlib.Probability.ConditionalProbability

namespace Network

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal

variable {X Y : Type*} [MeasurableSpace X]

/-- The projection of the measure on a cell is essentially full relative to
    the prescribed raw lower-dimensional sets. -/
def FormatFullOn (μ : Measure X) (π : X → Y) (Small : Set Y → Prop)
    (c : Set X) : Prop :=
  ∀ D, Small D → μ (c \ π ⁻¹' D) ≠ 0

/-- A finite cell decomposition of an essentially full piece has a
    projected essentially full member. Finiteness matters for atomic
    infinite-support laws. -/
theorem format_full_finite_cover (μ : Measure X) (π : X → Y)
    (Small : Set Y → Prop) (h0 : Small ∅) (hU : ∀ A B, Small A → Small B → Small (A ∪ B))
    {C : Set X} (hC : FormatFullOn μ π Small C)
    {I : Type*} (T : Finset I) (V : I → Set X)
    (hcover : C ⊆ ⋃ i ∈ T, V i) :
    ∃ i ∈ T, FormatFullOn μ π Small (V i) := by
  classical
  by_contra! hn
  have hn' : ∀ i : T, ∃ D, Small D ∧ μ (V i \ π ⁻¹' D) = 0 := by
    intro i
    specialize hn i i.property
    simpa [FormatFullOn] using hn
  choose D hD hz using hn'
  have hi : Small (⋃ i : T, D i) := by
    have hFin (U : Finset T) : Small (⋃ i ∈ U, D i) := by
      induction U using Finset.induction_on with
      | empty => simpa using h0
      | insert i U _ ih =>
        rw [Finset.set_biUnion_insert]
        exact hU _ _ (hD i) ih
    simpa using hFin Finset.univ
  apply hC _ hi
  have hs : C \ π ⁻¹' (⋃ i : T, D i) ⊆ ⋃ i : T, V i \ π ⁻¹' D i := by
    intro x hx
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (hcover hx.1)
    exact mem_iUnion.mpr ⟨⟨i, hi⟩, hxi, fun he => hx.2 (mem_iUnion.mpr ⟨⟨i, hi⟩, he⟩)⟩
  exact measure_mono_null hs (measure_iUnion_null hz)

/-- Existence of a minimum-dimensional full carrier and the essential
    fullness of its conditional graph law within that cell. -/
theorem format_minimum_full_cell (μ : Measure X) [IsFiniteMeasure μ]
    (π : X → Y) (Small : Set Y → Prop) (h0 : Small ∅)
    (hU : ∀ A B, Small A → Small B → Small (A ∪ B))
    (C : Set (FormatCell X)) (hM : ∀ c ∈ C, MeasurableSet c.carrier)
    (hex : ∃ c ∈ C, FormatFullOn μ π Small c.carrier) :
    ∃ c ∈ C, FormatFullOn μ π Small c.carrier ∧ μ c.carrier ≠ 0 ∧
      (∀ a ∈ C, FormatFullOn μ π Small a.carrier → c.dim ≤ a.dim) ∧
      (∀ A : Set X, (∃ T : Finset (FormatCell X),
        (∀ t ∈ T, t ∈ C ∧ t.dim < c.dim) ∧ A ⊆ ⋃ t ∈ T, t.carrier) →
        (μ[|c.carrier]) Aᶜ ≠ 0) := by
  classical
  let P (n : ℕ) := ∃ c ∈ C, c.dim = n ∧ FormatFullOn μ π Small c.carrier
  have hP : ∃ n, P n := by
    obtain ⟨c, hc, hf⟩ := hex
    exact ⟨c.dim, c, hc, rfl, hf⟩
  obtain ⟨c, hc, he, hf⟩ := Nat.find_spec hP
  have hμ : μ c.carrier ≠ 0 := by simpa using hf ∅ h0
  have hmin (a : FormatCell X) (ha : a ∈ C) (h : FormatFullOn μ π Small a.carrier) :
      c.dim ≤ a.dim := he.trans_le (Nat.find_min' hP ⟨a, ha, rfl, h⟩)
  refine ⟨c, hc, hf, hμ, hmin, fun A hA hz => ?_⟩
  obtain ⟨T, hT, hsub⟩ := hA
  have hz' : μ (c.carrier ∩ Aᶜ) = 0 := by
    rw [cond_apply (hM c hc)] at hz
    exact (mul_eq_zero.mp hz).resolve_left (by simp [measure_ne_top μ c.carrier])
  let V := c.carrier ∩ Aᶜ
  have hv : ¬ FormatFullOn μ π Small V :=
    fun h => h ∅ h0 (by simpa [V] using hz')
  let I := Option (FormatCell X)
  let S : Finset I := insert none (T.map ⟨some, Option.some_injective _⟩)
  let W : I → Set X := fun i => i.elim V FormatCell.carrier
  have hcover : c.carrier ⊆ ⋃ i ∈ S, W i := by
    intro x hx
    by_cases hxa : x ∈ A
    · obtain ⟨t, ht, hxt⟩ := mem_iUnion₂.mp (hsub hxa)
      exact mem_iUnion₂.mpr ⟨some t, by simp [S, ht], hxt⟩
    · exact mem_iUnion₂.mpr ⟨none, by simp [S], ⟨hx, hxa⟩⟩
  obtain ⟨i, hi, hfi⟩ := format_full_finite_cover μ π Small h0 hU hf S W hcover
  cases i with
  | none => exact hv hfi
  | some t =>
    have ht : t ∈ T := by simpa [S] using hi
    exact (not_lt_of_ge (hmin t (hT t ht).1 hfi)) (hT t ht).2

/-- Conditioning on a positive rectangle preserves independence. The
    normalization is the product of the reciprocal marginal masses. -/
theorem format_conditional_product {s : ℕ} {X : Fin s → Type*}
    [∀ i, MeasurableSpace (X i)]
    (μ : (i : Fin s) → Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    (C : (i : Fin s) → Set (X i)) (hm : ∀ i, MeasurableSet (C i))
    (hpos : ∀ i, μ i (C i) ≠ 0) :
    Measure.pi (fun i => (μ i)[|C i]) =
      (∏ i, (μ i (C i))⁻¹) • (Measure.pi μ).restrict (univ.pi C) := by
  have (i : Fin s) : IsProbabilityMeasure ((μ i)[|C i]) :=
    cond_isProbabilityMeasure (hpos i)
  apply Measure.pi_eq
  intro A hA
  rw [smul_apply, Measure.restrict_apply (MeasurableSet.univ_pi hA), inter_comm,
    ← Set.pi_inter_distrib, Measure.pi_pi]
  simp_rw [cond_apply (hm _)]
  rw [Finset.prod_mul_distrib, smul_eq_mul]

/-- Almost-sure success, after restriction to independently conditioned
    essentially full graph cells, has a relative-interior point. -/
theorem format_ae_interior {s : ℕ} {X : Fin s → Type*}
    [∀ i, MeasurableSpace (X i)] [∀ i, TopologicalSpace (X i)]
    (μ : (i : Fin s) → Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    (C : (i : Fin s) → Set (X i)) (hm : ∀ i, MeasurableSet (C i))
    (hpos : ∀ i, μ i (C i) ≠ 0)
    (Small : (i : Fin s) → Set (X i) → Prop)
    (hfull : ∀ i A, Small i A → (μ i)[Aᶜ | C i] ≠ 0)
    (R : Set (∀ i, X i)) (hR : Measure.pi μ Rᶜ = 0)
    (hboundary :
      let V := univ.pi C
      FormatSmall Small ((R ∩ V) \ interior (R ∪ Vᶜ))) :
    ∃ z ∈ univ.pi C, z ∈ interior (R ∪ (univ.pi C)ᶜ) := by
  let ρ := Measure.pi (fun i => (μ i)[|C i])
  let V := univ.pi C
  let B := (R ∩ V) \ interior (R ∪ Vᶜ)
  have (i : Fin s) : IsProbabilityMeasure ((μ i)[|C i]) :=
    cond_isProbabilityMeasure (hpos i)
  have hNV : ρ Vᶜ = 0 := by
    have hd : (Measure.pi μ).restrict V Vᶜ = 0 := by
      rw [Measure.restrict_apply' (MeasurableSet.univ_pi hm), compl_inter_self, measure_empty]
    dsimp only [ρ]
    rw [format_conditional_product μ C hm hpos, smul_apply, hd, smul_zero]
  have hNR : ρ Rᶜ = 0 := by
    have hd : (Measure.pi μ).restrict V Rᶜ = 0 :=
      nonpos_iff_eq_zero.mp ((Measure.restrict_apply_le _ _).trans_eq hR)
    dsimp only [ρ]
    rw [format_conditional_product μ C hm hpos, smul_apply, hd, smul_zero]
  have hNB : ρ Bᶜ ≠ 0 := format_small_compl (fun i => (μ i)[|C i]) Small hfull hboundary
  by_contra! h
  have hsub : Bᶜ ⊆ Vᶜ ∪ Rᶜ := by
    intro z hz
    by_cases hzV : z ∈ V
    · right
      intro hzR
      exact hz ⟨⟨hzR, hzV⟩, h z hzV⟩
    · exact Or.inl hzV
  exact hNB (measure_mono_null hsub (measure_union_null hNV hNR))

#print axioms Network.format_conditional_product
#print axioms Network.format_ae_interior
#print axioms Network.format_full_finite_cover
#print axioms Network.format_minimum_full_cell

end Network
