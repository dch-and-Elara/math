import ExtendEars.Fractional
import LongEars.Graph

namespace Journal.ExtendEars

open Forests Forests.LabelledGraph

variable {V W E : Type} {G : LabelledGraph V E} {H : LabelledGraph W E}
variable {g : Fin 2 → V} {h : Fin 2 → W} {L : Nat} {hl : 1 ≤ L}

/-- The two orders of the long-ear construction satisfy the common-forest
extension and restriction conditions for `2 * L` new labels. -/
theorem glue_forestExtension :
    ForestExtension G H (LongEars.glue G H g h L hl) (LongEars.glue H G h g L hl) where
  extend hleft hright homit :=
    ⟨LongEars.glue_forest hleft.1 hright.2 homit, LongEars.glue_forest hleft.2 hright.1 homit⟩
  restrict_left hf := ⟨LongEars.glue_forest_left hf.1, LongEars.glue_forest_left hf.2⟩

/-- The conclusions of Lemma 6 on the displayed long-ear graphs. -/
structure RelabelResult [Fintype E] (G : LabelledGraph V E) (H : LabelledGraph W E)
    (g : Fin 2 → V) (h : Fin 2 → W) (L : Nat) (hl : 1 ≤ L) (c : Nat) (β : ℝ) : Prop where
  labels : Fintype.card (LongEars.EarLabel E L) = 2 * Fintype.card E + 2 * L
  simpleLeft : (LongEars.glue G H g h L hl).Simple
  simpleRight : (LongEars.glue H G h g L hl).Simple
  twoConnectedLeft : (LongEars.glue G H g h L hl).TwoConnected
  twoConnectedRight : (LongEars.glue H G h g L hl).TwoConnected
  underlyingIso : UnderlyingIso (LongEars.glue G H g h L hl) (LongEars.glue H G h g L hl)
  commonInteger : (LongEars.glue G H g h L hl).ExactColouring (LongEars.glue H G h g L hl) c
  commonFractional : FractionalExact (LongEars.glue G H g h L hl) (LongEars.glue H G h g L hl) β

/-- Lemma 6 with arbitrary distinct terminals and the actual constructed graphs. -/
theorem lemma6_glue [Fintype E] (hG : G.Simple) (hH : H.Simple)
    (hGc : G.TwoConnected) (hHc : H.TwoConnected) (hg : g 0 ≠ g 1) (hh : h 0 ≠ h 1)
    {c : Nat} {β : ℝ} (hc : G.ExactColouring H c) (hf : FractionalExact G H β)
    (hβ₁ : 1 < β) (hβ : (2 * (L : ℝ)) / (2 * (L : ℝ) - 1) ≤ β) :
    RelabelResult G H g h L hl c β := by
  have hm : 2 ≤ 2 * L := by omega
  have hcut : ((2 * L : Nat) : ℝ) / (((2 * L : Nat) : ℝ) - 1) ≤ β := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using hβ
  obtain ⟨hint, hfrac⟩ := (glue_forestExtension (g := g) (h := h) (hl := hl)).coveringNumbers
    hm hβ₁ hcut hc hf
  exact ⟨LongEars.card_earLabel, LongEars.glue_simple hG hH hg hh, LongEars.glue_simple hH hG hh hg,
    LongEars.glue_twoConnected hGc hHc hg hh, LongEars.glue_twoConnected hHc hGc hh hg,
    LongEars.glue_underlyingIso (G := G) (H := H) (g := g) (h := h) (L := L) (hl := hl), hint, hfrac⟩

/-- Arbitrary-length version of Lemma 6 of the common-forests manuscript. -/
theorem lemma6 [Fintype V] [Fintype W] [Fintype E] (L : Nat) (hl : 1 ≤ L)
    (hG : G.Simple) (hH : H.Simple) (hGc : G.TwoConnected) (hHc : H.TwoConnected)
    {c : Nat} {β : ℝ} (hc : G.ExactColouring H c) (hf : FractionalExact G H β)
    (hβ₁ : 1 < β) (hβ : (2 * (L : ℝ)) / (2 * (L : ℝ) - 1) ≤ β) :
    ∃ (V₁ V₂ A : Type) (_ : Fintype V₁) (_ : Fintype V₂) (_ : Fintype A)
      (G₁ : LabelledGraph V₁ A) (G₂ : LabelledGraph V₂ A),
      Fintype.card A = 2 * Fintype.card E + 2 * L ∧ G₁.Simple ∧ G₂.Simple ∧
      G₁.TwoConnected ∧ G₂.TwoConnected ∧ UnderlyingIso G₁ G₂ ∧
      G₁.ExactColouring G₂ c ∧ FractionalExact G₁ G₂ β := by
  obtain ⟨v₀, v₁, _, hv, _, _⟩ := hGc.1
  obtain ⟨w₀, w₁, _, hw, _, _⟩ := hHc.1
  let g : Fin 2 → V := fun i => if i.val = 0 then v₀ else v₁
  let h : Fin 2 → W := fun i => if i.val = 0 then w₀ else w₁
  have hg : g 0 ≠ g 1 := by simpa [g] using hv
  have hh : h 0 ≠ h 1 := by simpa [h] using hw
  have r := lemma6_glue (hl := hl) hG hH hGc hHc hg hh hc hf hβ₁ hβ
  exact ⟨_, _, _, inferInstance, inferInstance, inferInstance,
    LongEars.glue G H g h L hl, LongEars.glue H G h g L hl,
    r.labels, r.simpleLeft, r.simpleRight, r.twoConnectedLeft, r.twoConnectedRight, r.underlyingIso,
    r.commonInteger, r.commonFractional⟩

#print axioms glue_forestExtension
#print axioms lemma6_glue
#print axioms lemma6

end Journal.ExtendEars
