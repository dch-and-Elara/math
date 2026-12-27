import Network.FormatAtlasSuccess
import Network.FormatTypes

namespace Network

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal

/-- A chart of one cell. The two coordinate maps are total definable
    extensions of the chart on its natural domain. -/
structure FormatLawChart (m : ℕ) where
  rank : ℕ
  cell : Set (Block m)
  pack : Block m → Block rank
  unpack : Block rank → Block m
  inverse : ∀ x ∈ cell, unpack (pack x) = x

/-- The geometric operations needed to pass from arbitrary small definable
    sets to cells. `Below r` includes all definable sets of dimension at most
    `r`. `Small r` consists of definable subsets of `ℝ^r` of dimension less
    than `r`. The chart splitting field is the smooth cell and coordinate
    chart theorem, and the transfer field is dimension invariance on a chart. -/
structure FormatLawChartTheory (m : ℕ) (D : FormatDefinability) where
  Below : ℕ → Set (Block m) → Prop
  Small : (r : ℕ) → Set (Block r) → Prop
  belowMeasurable : ∀ r A, Below r A → MeasurableSet A
  empty : ∀ r, Below r ∅
  mono : ∀ {r t A}, r ≤ t → Below r A → Below t A
  all : Below m univ
  split : ∀ r A, Below r A → ∃ C : ℕ → FormatLawChart m,
    A = ⋃ j, (C j).cell ∧ ∀ j, (C j).rank ≤ min r m ∧ Below (C j).rank (C j).cell ∧
      D.Map (C j).pack ∧ D.Map (C j).unpack ∧ Measurable (C j).pack ∧ Measurable (C j).unpack ∧
      ∀ E, Small (C j).rank E → MeasurableSet E →
        if (C j).rank = 0 then E = ∅ else Below ((C j).rank-1) ((C j).cell ∩ (C j).pack ⁻¹' E)

/-- A law atlas with the maximal layers and the one-symbol law obtained by
    conditioning on a measurable chart label. -/
structure FormatLayeredAtlas {m : ℕ} (D : FormatDefinability) (T : FormatLawChartTheory m D)
    (μ : Measure (Block m)) where
  atlas : FormatSymbolAtlas (Block m) (ℕ × ℕ)
  layer : ℕ → Set (Block m)
  layer_mono : Monotone layer
  layer_cover : ∀ r, FormatCountableCover (T.Below r) (layer r)
  layer_max : ∀ r A, FormatCountableCover (T.Below r) A → μ A ≤ μ (layer r)
  tag_measurable : Measurable atlas.tag
  rank_le : ∀ i, atlas.rank i ≤ m
  rank_layer : ∀ᵐ x ∂μ, ∀ r, atlas.rank (atlas.tag x) ≤ r ↔ x ∈ layer r
  pack_measurable : ∀ i, Measurable (atlas.pack i)
  unpack_measurable : ∀ i, Measurable (atlas.unpack i)
  pack_definable : ∀ i, D.Map (atlas.pack i)
  unpack_definable : ∀ i, D.Map (atlas.unpack i)
  parameter_null : ∀ i E, T.Small (atlas.rank i) E → MeasurableSet E →
    ((μ[|atlas.tag ⁻¹' {i}]).map (atlas.pack i)) E = 0

private noncomputable def formatFirstChart {X : Type} (C : ℕ → ℕ → Set X)
    (h : ∀ x, ∃ r, ∃ k, x ∈ C r k) (x : X) : ℕ × ℕ := by
  classical
  exact (Nat.find (h x), Nat.find (Nat.find_spec (h x)))

private theorem format_first_chart_fiber {X : Type} (C : ℕ → ℕ → Set X)
    (h : ∀ x, ∃ r, ∃ k, x ∈ C r k) (r k : ℕ) :
    formatFirstChart C h ⁻¹' {(r,k)} =
      formatPriorityPiece (C r) k \ ⋃ t < r, ⋃ l, C t l := by
  classical
  ext x
  simp only [mem_preimage,mem_singleton_iff,formatFirstChart,formatPriorityPiece,
    mem_sdiff,mem_iUnion,not_exists]
  constructor
  · intro he
    have h₁ : Nat.find (h x) = r := congrArg Prod.fst he
    have h₂ : Nat.find (Nat.find_spec (h x)) = k := congrArg Prod.snd he
    rw [← h₁,← h₂]
    exact ⟨⟨Nat.find_spec (Nat.find_spec (h x)),fun l hl => Nat.find_min _ hl⟩,
      fun t ht l hl => Nat.find_min (h x) ht ⟨l,hl⟩⟩
  · rintro ⟨⟨hx,hk⟩,hr⟩
    have he : Nat.find (h x) = r := le_antisymm (Nat.find_min' (h x) ⟨k,hx⟩)
      (le_of_not_gt fun hh => (Nat.find_spec (h x)).elim fun j hj => hr _ hh _ hj)
    apply Prod.ext
    · exact he
    · have hx' : x ∈ C (Nat.find (h x)) k := he.symm ▸ hx
      have hk' (l : ℕ) (hl : l < k) : x ∉ C (Nat.find (h x)) l := he.symm ▸ hk l hl
      change Nat.find (Nat.find_spec (h x)) = k
      exact le_antisymm (Nat.find_min' _ hx')
        (le_of_not_gt fun hh => hk' _ hh (Nat.find_spec (Nat.find_spec (h x))))

/-- Build the actual Borel chart selector from maximal countable layers.
    Earlier layers are removed by priority selection. Charts of a smaller
    rank inside the new layer receive zero probability. -/
theorem format_maximal_layers_to_atlas {m : ℕ} (D : FormatDefinability)
    (T : FormatLawChartTheory m D) (μ : Measure (Block m)) [IsProbabilityMeasure μ] :
    Nonempty (FormatLayeredAtlas D T μ) := by
  classical
  obtain ⟨L,hLmon,hL,hLn,hLmax⟩ := format_nested_layers μ T.Below T.belowMeasurable T.empty
    (fun _ _ h _ => T.mono h)
  let V (r : ℕ) := if m ≤ r then (univ : Set (Block m)) else L r
  have hVmon : Monotone V := by
    intro r t hrt
    by_cases hr : m ≤ r
    · simp [V,hr,hr.trans hrt]
    · by_cases ht : m ≤ t
      · simp [V,ht]
      · simpa [V,hr,ht] using hLmon hrt
  have hV (r : ℕ) : FormatCountableCover (T.Below r) (V r) := by
    by_cases h : m ≤ r
    · simp only [V,ite_eq_left h]
      exact ⟨fun _ => univ,fun _ => T.mono h T.all,(iUnion_const _).symm⟩
    · simpa [V,h] using hL r
  have hnull (r : ℕ) (A : Set (Block m)) (hA : T.Below r A) : μ (A \ V r) = 0 := by
    by_cases h : m ≤ r
    · simp [V,h]
    · simpa [V,h] using hLn r A ⟨fun _ => A,fun _ => hA,(iUnion_const _).symm⟩
  have hmax (r : ℕ) (A : Set (Block m)) (hA : FormatCountableCover (T.Below r) A) : μ A ≤ μ (V r) := by
    by_cases h : m ≤ r
    · simpa [V,h] using (measure_mono (μ := μ) (subset_univ A))
    · simpa [V,h] using hLmax r A hA
  have hCover := hV
  choose W hW hWe using hV
  choose C hCW hC using fun r k => T.split r (W r k) (hW r k)
  let e := Denumerable.eqv (ℕ × ℕ)
  let chart (r j : ℕ) := C r (e.symm j).1 (e.symm j).2
  let cell (r j : ℕ) := (chart r j).cell
  have hcell (r : ℕ) : V r = ⋃ j, cell r j := by
    rw [hWe r]
    ext x
    simp only [mem_iUnion]
    constructor
    · rintro ⟨k,hk⟩
      rw [hCW r k,mem_iUnion] at hk
      obtain ⟨j,hj⟩ := hk
      exact ⟨e (k,j),by simpa [cell,chart] using hj⟩
    · rintro ⟨j,hj⟩
      exact ⟨(e.symm j).1,by rw [hCW,mem_iUnion]; exact ⟨(e.symm j).2,hj⟩⟩
  have hex (x : Block m) : ∃ r j, x ∈ cell r j := by
    refine ⟨m,?_⟩
    have hx : x ∈ V m := by simp [V]
    rwa [hcell m,mem_iUnion] at hx
  let tag := formatFirstChart cell hex
  let rank (i : ℕ × ℕ) := (chart i.1 i.2).rank
  have htagCell (x : Block m) : x ∈ cell (tag x).1 (tag x).2 := by
    dsimp only [tag,formatFirstChart]
    exact Nat.find_spec (Nat.find_spec (hex x))
  let atlas : FormatSymbolAtlas (Block m) (ℕ × ℕ) :=
    ⟨tag,rank,(fun i => (chart i.1 i.2).pack),(fun i => (chart i.1 i.2).unpack),
      fun x => (chart (tag x).1 (tag x).2).inverse x (htagCell x)⟩
  have hcm (r k : ℕ) : MeasurableSet (cell r k) := T.belowMeasurable _ _ (hC r _ _).2.1
  have htag : Measurable tag := by
    refine measurable_to_countable' fun i => ?_
    obtain ⟨r,k⟩ := i
    rw [show tag ⁻¹' {(r,k)} = _ from format_first_chart_fiber cell hex r k]
    exact ((hcm r k).diff (.iUnion fun l => .iUnion fun _ : l < k => hcm r l)).diff
      (.iUnion fun t => .iUnion fun _ : t < r => .iUnion fun l => hcm t l)
  have hbound (i : ℕ × ℕ) : rank i ≤ min i.1 m := (hC i.1 _ _).1
  have hBD (i : ℕ × ℕ) : T.Below (rank i) (cell i.1 i.2) := (hC i.1 _ _).2.1
  have hsub (i : ℕ × ℕ) : tag ⁻¹' {i} ⊆ cell i.1 i.2 := by
    rintro x hx
    have he : tag x = i := hx
    rw [← he]
    exact htagCell x
  have hprior (i : ℕ × ℕ) {t : ℕ} (ht : t < i.1) : tag ⁻¹' {i} ⊆ (V t)ᶜ := by
    obtain ⟨r,k⟩ := i
    rw [show tag ⁻¹' {(r,k)} = _ from format_first_chart_fiber cell hex r k]
    intro x hx hxt
    rw [hcell t,mem_iUnion] at hxt
    obtain ⟨j,hj⟩ := hxt
    exact hx.2 (mem_iUnion.mpr ⟨t,mem_iUnion.mpr ⟨ht,mem_iUnion.mpr ⟨j,hj⟩⟩⟩)
  have haerank : ∀ᵐ x ∂μ, rank (tag x) = (tag x).1 := by
    apply ae_iff.mpr
    apply measure_mono_null (t := ⋃ i : ℕ × ℕ, if rank i < i.1 then tag ⁻¹' {i} else ∅) _
      (measure_iUnion_null fun i => ?_)
    · intro x hx
      have hh : rank (tag x) < (tag x).1 := lt_of_le_of_ne ((hbound _).trans (min_le_left _ _)) hx
      exact mem_iUnion.mpr ⟨tag x,by simp [hh]⟩
    · by_cases h : rank i < i.1
      · rw [ite_eq_left h]
        exact measure_mono_null (t := cell i.1 i.2 \ V (rank i))
          (fun _ hx => ⟨hsub i hx,hprior i h hx⟩) (hnull _ _ (hBD i))
      · simp [h]
  refine ⟨⟨atlas,V,hVmon,hCover,hmax,htag,fun i => (hbound i).trans (min_le_right _ _),?_,
    (fun i => (hC i.1 _ _).2.2.2.2.1),(fun i => (hC i.1 _ _).2.2.2.2.2.1),
    (fun i => (hC i.1 _ _).2.2.1),(fun i => (hC i.1 _ _).2.2.2.1),?_⟩⟩
  · filter_upwards [haerank] with x hx
    intro r
    change rank (tag x) ≤ r ↔ x ∈ V r
    rw [hx]
    constructor
    · intro h
      exact hVmon h (by rw [hcell]; exact mem_iUnion.mpr ⟨(tag x).2,hsub _ rfl⟩)
    · intro hr
      by_contra! h
      exact hprior (tag x) h rfl hr
  · intro i E hE hmE
    have hh := (hC i.1 _ _).2.2.2.2.2.2 E hE hmE
    change (if rank i = 0 then E = ∅ else T.Below (rank i-1) (cell i.1 i.2 ∩ (atlas.pack i) ⁻¹' E)) at hh
    by_cases h : rank i = 0
    · have he : E = ∅ := by simpa only [ite_eq_left h] using hh
      rw [he,measure_empty]
    · have he : T.Below (rank i-1) (cell i.1 i.2 ∩ (atlas.pack i) ⁻¹' E) := by
        simpa only [ite_eq_right h] using hh
      have hr : rank i-1 < i.1 := (Nat.sub_lt (Nat.pos_of_ne_zero h) (by decide)).trans_le
        ((hbound i).trans (min_le_left _ _))
      apply format_layer_chart_law μ (atlas.pack i) ((hC i.1 _ _).2.2.2.2.1)
        (htag (measurableSet_singleton i)) (hsub i) (hprior i hr) (fun Z => Z = E)
      · rintro Z _ rfl
        exact hnull _ _ he
      · exact hmE
      · rfl

#print axioms Network.format_maximal_layers_to_atlas

end Network
