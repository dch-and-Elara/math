import Mathlib.LinearAlgebra.Matrix.Rank

/-! The column rank of an oriented incidence matrix, including isolated vertices. -/

open Set
open scoped Classical Matrix

namespace SS3

variable {E V : Type*}

/-- Vertices are related when they lie in the same component of the selected edges. -/
def incidenceSetoid (a b : E → V) (S : Set E) : Setoid V :=
  Relation.EqvGen.setoid (fun x y => ∃ e ∈ S, a e = x ∧ b e = y)

/-- The components partition the entire vertex type, including isolated vertices. -/
abbrev IncidenceComponent (a b : E → V) (S : Set E) := Quotient (incidenceSetoid a b S)

noncomputable def incidenceComponentCount (a b : E → V) (S : Set E) : ℕ :=
  Nat.card (IncidenceComponent a b S)

/-- Every pair of vertices lies in the same component. -/
def IncidenceConnected (a b : E → V) (S : Set E) : Prop :=
  ∀ x y : V, (incidenceSetoid a b S).r x y

theorem incidence_endpoints_related (a b : E → V) {S : Set E} {e : E} (he : e ∈ S) :
    (incidenceSetoid a b S).r (a e) (b e) :=
  .rel _ _ ⟨e, he, rfl, rfl⟩

theorem IncidenceConnected.mono {a b : E → V} {S T : Set E}
    (h : IncidenceConnected a b S) (hST : S ⊆ T) : IncidenceConnected a b T := by
  intro x y
  have hrel : (fun u v => ∃ e ∈ S, a e = u ∧ b e = v) ≤
      (fun u v => ∃ e ∈ T, a e = u ∧ b e = v) :=
    fun _ _ ⟨e, he, ha, hb⟩ => ⟨e, hST he, ha, hb⟩
  exact Relation.EqvGen.mono hrel x y (h x y)

private theorem incidence_eq_of_related {a b : E → V} {S : Set E} {α : Type*} (f : V → α)
    (hf : ∀ e ∈ S, f (a e) = f (b e)) {x y : V} (h : (incidenceSetoid a b S).r x y) :
    f x = f y := by
  change Relation.EqvGen _ x y at h
  induction h with
  | rel _ _ h => obtain ⟨e, he, rfl, rfl⟩ := h; exact hf e he
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Connectivity is equivalent to the existence of an edge across each nontrivial cut. -/
theorem incidenceConnected_iff_cuts (a b : E → V) (S : Set E) :
    IncidenceConnected a b S ↔ ∀ U : Set V, U.Nonempty → Uᶜ.Nonempty →
      ∃ e ∈ S, (a e ∈ U ∧ b e ∉ U) ∨ (b e ∈ U ∧ a e ∉ U) := by
  constructor
  · intro h U ⟨x, hx⟩ ⟨y, hy⟩
    by_contra hn
    apply hy
    have hsame : ∀ e ∈ S, (a e ∈ U) = (b e ∈ U) := by
      intro e he
      apply propext
      exact ⟨fun ha => by_contra (fun hb => hn ⟨e, he, Or.inl ⟨ha, hb⟩⟩),
        fun hb => by_contra (fun ha => hn ⟨e, he, Or.inr ⟨hb, ha⟩⟩)⟩
    exact incidence_eq_of_related (· ∈ U) hsame (h x y) ▸ hx
  · intro h x y
    by_contra hxy
    let U : Set V := {v | (incidenceSetoid a b S).r x v}
    obtain ⟨e, he, hcut⟩ := h U ⟨x, (incidenceSetoid a b S).iseqv.refl x⟩ ⟨y, hxy⟩
    have hr := incidence_endpoints_related a b he
    rcases hcut with ⟨ha, hb⟩ | ⟨hb, ha⟩
    · exact hb ((incidenceSetoid a b S).iseqv.trans ha hr)
    · exact ha ((incidenceSetoid a b S).iseqv.trans hb ((incidenceSetoid a b S).iseqv.symm hr))

theorem incidenceConnected_iff_componentCount_eq_one [Finite V] [Nonempty V]
    (a b : E → V) (S : Set E) : IncidenceConnected a b S ↔ incidenceComponentCount a b S = 1 := by
  have hsub : IncidenceConnected a b S ↔ Subsingleton (IncidenceComponent a b S) := by
    refine ⟨fun h => ⟨fun x y => ?_⟩, fun h x y => ?_⟩
    · induction x, y using Quotient.inductionOn₂ with
      | _ u v => exact Quotient.sound (h u v)
    · exact Quotient.exact (h.elim (Quotient.mk _ x) (Quotient.mk _ y))
  rw [hsub, incidenceComponentCount, Nat.card_eq_one_iff_unique]
  exact ⟨fun h => ⟨h, ⟨Quotient.mk _ (Classical.choice ‹Nonempty V›)⟩⟩, And.left⟩

/-- The oriented edge column has sign `+1` at `a e` and `-1` at `b e`. A loop gives zero. -/
noncomputable def incidenceColumn (K : Type*) [Field K] (a b : E → V) (e : E) : V → K :=
  Pi.single (a e) 1 - Pi.single (b e) 1

/-- The matrix with all vertices as rows and the selected edges as columns. -/
noncomputable def incidenceMatrix (K : Type*) [Field K] (a b : E → V) (S : Set E) : Matrix V S K :=
  fun v e => incidenceColumn K a b e v

private theorem incidenceMatrix_transpose_apply {K : Type*} [Field K] [Fintype V]
    (a b : E → V) (S : Set E)
    (f : V → K) (e : S) : (incidenceMatrix K a b S)ᵀ.mulVecLin f e = f (a e) - f (b e) := by
  change (Pi.single (a e) 1 - Pi.single (b e) 1) ⬝ᵥ f = _
  rw [sub_dotProduct, single_dotProduct, single_dotProduct, one_mul, one_mul]

/-- The transpose kernel consists of scalar functions lifted from the component quotient. -/
noncomputable def incidenceTransposeKerEquiv [Fintype V] (K : Type*) [Field K]
    (a b : E → V) (S : Set E) :
    (IncidenceComponent a b S → K) ≃ₗ[K] (incidenceMatrix K a b S)ᵀ.mulVecLin.ker where
  toFun f := ⟨fun v => f (Quotient.mk _ v), LinearMap.mem_ker.2 (funext fun e => by
    change _ = (0 : K)
    rw [incidenceMatrix_transpose_apply, sub_eq_zero]
    exact congrArg f (Quotient.sound (incidence_endpoints_related a b e.property)))⟩
  invFun f := Quotient.lift (f : V → K) (fun _ _ h => incidence_eq_of_related _ (fun e he => by
    have hz := congrFun (LinearMap.mem_ker.1 f.property) ⟨e, he⟩
    change _ = (0 : K) at hz
    rw [incidenceMatrix_transpose_apply] at hz
    exact sub_eq_zero.1 hz) h)
  left_inv f := funext fun x => Quotient.inductionOn x (fun _ => rfl)
  right_inv _ := Subtype.ext rfl
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl

/-- Additive form of the rank formula over any field. -/
theorem incidenceMatrix_rank_add_components [Finite V] [Finite E] (K : Type*) [Field K]
    (a b : E → V) (S : Set E) :
    (incidenceMatrix K a b S).rank + incidenceComponentCount a b S = Nat.card V := by
  let := Fintype.ofFinite V
  let := Fintype.ofFinite (IncidenceComponent a b S)
  have hr := (incidenceMatrix K a b S)ᵀ.mulVecLin.finrank_range_add_finrank_ker
  rwa [Matrix.finrank_range_mulVecLin, Matrix.rank_transpose,
    ← (incidenceTransposeKerEquiv K a b S).finrank_eq,
    Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
    ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card] at hr

/-- The rank on an arbitrary set of edges equals the number of vertices minus the components. -/
theorem incidenceMatrix_rank [Finite V] [Finite E] (K : Type*) [Field K]
    (a b : E → V) (S : Set E) :
    (incidenceMatrix K a b S).rank = Nat.card V - incidenceComponentCount a b S := by
  have h := incidenceMatrix_rank_add_components K a b S
  omega

theorem incidenceColumn_finrank_span [Finite V] [Finite E] (K : Type*) [Field K]
    (a b : E → V) (S : Set E) :
    Module.finrank K (Submodule.span K (incidenceColumn K a b '' S)) =
      Nat.card V - incidenceComponentCount a b S := by
  have hcols : Set.range (incidenceMatrix K a b S).col = incidenceColumn K a b '' S := by
    ext v
    exact ⟨fun ⟨e, he⟩ => ⟨e, e.property, he⟩, fun ⟨e, he, hv⟩ => ⟨⟨e, he⟩, hv⟩⟩
  rw [← hcols, Matrix.finrank_span_range_col, incidenceMatrix_rank]

/-- On a nonempty vertex set, rank `|V| - 1` characterizes connectivity. -/
theorem incidenceMatrix_rank_eq_card_sub_one_iff [Finite V] [Nonempty V] [Finite E]
    (K : Type*) [Field K] (a b : E → V) (S : Set E) :
    (incidenceMatrix K a b S).rank = Nat.card V - 1 ↔ IncidenceConnected a b S := by
  rw [incidenceConnected_iff_componentCount_eq_one]
  have hr := incidenceMatrix_rank_add_components K a b S
  have hp : 0 < Nat.card V := Nat.card_pos
  omega

end SS3
