import Network.FormatAtlasPacking
import Mathlib.Algebra.Order.Floor.Ring

namespace Network

open Set

/-- Singleton nonnegative integers, their open gaps and the negative ray
    form a countable cover on which metadata reading has a fixed value. -/
inductive FormatMetadataStrip where
  | point (k : ℕ)
  | gap (k : ℕ)
  | negative

instance : Countable FormatMetadataStrip := by
  let code : FormatMetadataStrip → Option (ℕ ⊕ ℕ)
    | .point k => some (Sum.inl k)
    | .gap k => some (Sum.inr k)
    | .negative => none
  apply Function.Injective.countable (f := code)
  intro i j h
  cases i <;> cases j <;> simp_all [code]

def FormatMetadataStrip.region : FormatMetadataStrip → Set ℝ
  | .point k => {(k:ℝ)}
  | .gap k => Ioo (k:ℝ) ((k:ℝ)+1)
  | .negative => Iio 0

theorem format_metadata_strips_cover (t : ℝ) : ∃ i : FormatMetadataStrip, t ∈ i.region := by
  by_cases ht : t < 0
  · exact ⟨.negative,ht⟩
  let k := ⌊t⌋₊
  have hk := Nat.floor_le (le_of_not_gt ht)
  by_cases he : t = (k:ℝ)
  · exact ⟨.point k,he⟩
  exact ⟨.gap k,lt_of_le_of_ne hk (Ne.symm he),Nat.lt_floor_add_one t⟩

theorem format_metadata_read_strip {M : Type} [Encodable M] [Nonempty M]
    (i : FormatMetadataStrip) : ∃ m : M, ∀ t ∈ i.region,
      Function.invFun (fun j : M => (Encodable.encode j : ℝ)) t = m := by
  let e (j : M) : ℝ := Encodable.encode j
  change ∃ m : M, ∀ t ∈ i.region, Function.invFun e t = m
  cases i with
  | point k =>
    exact ⟨Function.invFun e k, fun _ ht => congrArg (Function.invFun e) ht⟩
  | negative =>
    refine ⟨Classical.choice inferInstance, fun t ht => Function.invFun_neg ?_⟩
    rintro ⟨j,rfl⟩
    change e j < 0 at ht
    exact (not_lt_of_ge (show 0 ≤ e j from Nat.cast_nonneg _)) ht
  | gap k =>
    refine ⟨Classical.choice inferInstance, fun t ht => Function.invFun_neg ?_⟩
    rintro ⟨j,rfl⟩
    have hl : (k:ℝ) < (Encodable.encode j:ℝ) := ht.1
    have hu : (Encodable.encode j:ℝ) < (k:ℝ)+1 := ht.2
    have hl' : k < Encodable.encode j := by exact_mod_cast hl
    have hu' : Encodable.encode j < k+1 := by exact_mod_cast hu
    omega

/-- The global map can agree with a definable extension on each piece
    of a countable cover. Restricting the extension cuts out its graph. -/
def FormatPiecewise (D : FormatDefinability) {X Y : Type} (f : X → Y) : Prop :=
  ∃ (I : Type) (_ : Countable I) (U : I → Set X) (g : I → X → Y),
    (∀ x, ∃ i, x ∈ U i) ∧ ∀ i, D.Rel (U i) ∧ D.Map (g i) ∧ EqOn f (g i) (U i)

variable {s d r b : ℕ} {S : SideInfo s} {A : Type}

/-- Countably piecewise definability is a property of the actual metadata
    decoder. The formulas on singleton and gap strips use only fixed chart
    functions, the authorized raw ports and a finite linear map. -/
theorem format_metadata_decoder_piecewise {M : Type} [Encodable M] [Nonempty M]
    (D : FormatDefinability) (tag : (Fin s → Fin d → A) → M) (chart : M → FormatMaskCharts A s d r)
    (lin : GraphLinearIndexCode S r b)
    (hp : ∀ j i, D.Map ((chart j).pack i)) (hu : ∀ j i, D.Map ((chart j).unpack i))
    (hl : ∀ i, D.Map (fun z => lin.receive i z)) (i : Fin s)
    (hs : ∀ q : FormatMetadataStrip, D.Rel
      {z : Block (1+b) × ((j : S i) → Fin d → A) | z.1 (Fin.castAdd b 0) ∈ q.region}) :
    FormatPiecewise D ((formatMetadataCode tag chart lin).decode i) := by
  choose m hm using fun q => format_metadata_read_strip (M := M) q
  let g (q : FormatMetadataStrip) (z : Block (1+b) × ((j : S i) → Fin d → A)) :=
    (chart (m q)).unpack i (lin.receive i (fun k => z.1 (Fin.natAdd 1 k),
      fun j => (chart (m q)).pack j (z.2 j)))
  refine ⟨FormatMetadataStrip, inferInstance,
    fun q => {z | z.1 (Fin.castAdd b 0) ∈ q.region},g,
    fun z => format_metadata_strips_cover (z.1 (Fin.castAdd b 0)), fun q => ⟨hs q,?_,?_⟩⟩
  · apply D.comp (g := (chart (m q)).unpack i) _ (hu _ _)
    apply D.comp (g := fun z => lin.receive i z) _ (hl i)
    exact D.pair (D.tuple fun k => D.comp D.fst (D.eval (Fin.natAdd 1 k)))
      (D.tuple fun j => D.comp (D.comp D.snd (D.eval j)) (hp _ _))
  · intro z hz
    unfold formatMetadataCode
    dsimp only
    rw [hm q _ hz]

#print axioms Network.format_metadata_decoder_piecewise

/-- Both atlas constructions use this decoder with their chosen padded
    dimension. The unbounded mask count is allowed by the piece class. -/
theorem format_atlas_metadata_piecewise {I : Type} [Encodable I] [Nonempty I]
    (D : FormatDefinability) (hconst : ∀ {X Y : Type} (y : Y), D.Map (fun _ : X => y))
    (atlas : FormatSymbolAtlas A I) (hp : ∀ j, D.Map (atlas.pack j)) (hu : ∀ j, D.Map (atlas.unpack j))
    (lin : GraphLinearIndexCode S r b) (hl : ∀ i, D.Map (fun z => lin.receive i z)) (i : Fin s)
    (hs : ∀ q : FormatMetadataStrip, D.Rel
      {z : Block (1+b) × ((j : S i) → Fin d → A) | z.1 (Fin.castAdd b 0) ∈ q.region}) :
    FormatPiecewise D ((formatMetadataCode (fun (x : Fin s → Fin d → A) i k => atlas.tag (x i k))
      (fun mask => formatAtlasMaskCharts atlas mask r) lin).decode i) :=
  format_metadata_decoder_piecewise D _ _ lin
    (fun mask j => (format_atlas_mask_definable D hconst atlas hp hu mask r j).1)
    (fun mask j => (format_atlas_mask_definable D hconst atlas hp hu mask r j).2) hl i hs

#print axioms Network.format_atlas_metadata_piecewise

end Network
