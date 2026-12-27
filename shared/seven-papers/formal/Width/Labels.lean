import Width.Compression
import Mathlib.Basic.Real.Basic
import Mathlib.Basic.Countable.Basic

namespace Width

/-- Keep the length and integral matrix as label data, even if two
    normalized matrices are equal. -/
structure GapLabel (q : ℕ) (D : Type*) where
  length : ℕ
  positive : 0 < length
  entries : Matrix D D ℕ
  bounded : ∀ i j, entries i j ≤ q^length

theorem gapLabel_key_injective {q : ℕ} {D : Type*} :
    Function.Injective (fun g : GapLabel q D => (g.length, g.entries)) := by
  rintro ⟨l,hl,M,hM⟩ ⟨l',hl',M',hM'⟩ he
  cases (Prod.mk.inj he).1
  cases (Prod.mk.inj he).2
  rfl

instance {q : ℕ} {D : Type*} [Finite D] : Countable (GapLabel q D) :=
  by
    let : Countable (ℕ × Matrix D D ℕ) := by change Countable (ℕ × (D → D → ℕ)); infer_instance
    exact gapLabel_key_injective.countable

/-- The number of labels below each length cutoff is finite, uniformly in
    the widths of all discarded layers. -/
theorem finite_gapLabel_cutoff (q : ℕ) (D : Type*) [Finite D] (L : ℕ) :
    Set.Finite {g : GapLabel q D | g.length ≤ L} := by
  classical
  let F := {g : GapLabel q D // g.length ≤ L}
  have hbound (g : F) (i j : D) : g.val.entries i j < (q+1)^L + 1 := by
    apply Nat.lt_succ_of_le
    calc
      _ ≤ q^g.val.length := g.val.bounded i j
      _ ≤ (q+1)^g.val.length := Nat.pow_le_pow_left (Nat.le_succ _) _
      _ ≤ (q+1)^L := Nat.pow_le_pow_right (Nat.succ_pos _) g.property
  let f : F → Fin (L+1) × (D → D → Fin ((q+1)^L + 1)) := fun g =>
    (⟨g.val.length, Nat.lt_succ_of_le g.property⟩, fun i j => ⟨g.val.entries i j,hbound g i j⟩)
  have hf : Function.Injective f := by
    intro g h he
    apply Subtype.ext
    apply gapLabel_key_injective
    refine Prod.ext (congrArg (fun z => z.1.val) he) ?_
    funext i j
    exact congrArg (fun z => (z.2 i j).val) he
  let : Finite F := Finite.of_injective f hf
  exact Set.toFinite _

/-- Form a compressed padded label from any one block. Each occupied row
    and column is assigned a physical endpoint, while padding gives zeros. -/
noncomputable def compressedLabel {A S D : Type*} [Fintype A] [Fintype S]
    {r : A → A → Prop} {E : Edges A S} {n i m : ℕ} {s t : S}
    (C : Code r E n s t) (hm : 0 < m)
    (src : D → Option S) (dst : D → Option S)
    (hs : ∀ j u, src j = some u → ∃ a : Path A S, a.length = i ∧ Walk E 0 s a u)
    (ht : ∀ j v, dst j = some v → ∃ b : Path A S, i+m+b.length = n ∧ Walk E (i+m) v b t) :
    GapLabel (Fintype.card A) D where
  length := m
  positive := hm
  entries j k := match dst j, src k with
    | some v, some u => block E i m v u
    | _, _ => 0
  bounded j k := by
    split
    · rename_i v u hv hu
      obtain ⟨a,ha,hA⟩ := hs k u hu
      obtain ⟨b,hb,hB⟩ := ht j v hv
      exact block_entry_le C ha hb hA hB
    · exact Nat.zero_le _

noncomputable def GapLabel.normalized {q : ℕ} {D : Type*} (τ : ℝ) (g : GapLabel q D) :
    Matrix D D ℝ := fun i j => (g.entries i j : ℝ) / τ^g.length

end Width



