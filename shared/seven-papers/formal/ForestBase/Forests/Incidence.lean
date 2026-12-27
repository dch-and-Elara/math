import Forests.Graph
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.Algebra.Module.Rat

namespace Journal.Forests

open LabelledGraph BigOperators

section Incidence

variable {V E : Type} [DecidableEq V]

def vertexVector (u : V) : V → ℚ := fun v => if v = u then 1 else 0

def edgeVector (u v : V) : V → ℚ := vertexVector u - vertexVector v

theorem edgeVector_trans (u v w : V) : edgeVector u v + edgeVector v w = edgeVector u w := by
  simp [edgeVector, sub_add_sub_cancel]

theorem edgeVector_reverse (u v : V) : edgeVector v u = -edgeVector u v := by
  simp [edgeVector, neg_sub]

theorem edgeVector_mem_of_reach {adj : V → V → Prop} (S : Submodule ℚ (V → ℚ))
    (ha : ∀ a b, adj a b → edgeVector a b ∈ S) {u v : V} (p : Reach adj u v) :
    edgeVector u v ∈ S := by
  induction p with
  | refl => simp [edgeVector]
  | tail h he ih =>
    rw [← edgeVector_trans _ _ _]
    exact S.add_mem ih (ha _ _ he)

def incidence (G : LabelledGraph V E) (e : E) : V → ℚ :=
  edgeVector (G.ends e).1 (G.ends e).2

theorem forest_linearIndependent [Fintype V] {G : LabelledGraph V E} {s : E → Prop}
    (h : G.Forest s) : LinearIndependent ℚ (fun e : Subtype s => incidence G e.val) := by
  classical
  rw [linearIndependent_iff']
  intro f weights hz e he
  obtain ⟨cut, hl, hr, hcut⟩ := forest_iff_cuts.mp h e.val e.property
  let u := Finset.univ.filter cut
  have cut_vertex (v : V) : ∑ a ∈ u, vertexVector v a = if cut v then 1 else 0 := by
    simp [vertexVector, u]
  have cut_edge (j : Subtype s) : ∑ a ∈ u, incidence G j.val a = if j = e then 1 else 0 := by
    simp only [incidence, edgeVector, Pi.sub_apply, Finset.sum_sub_distrib, cut_vertex]
    by_cases hj : j = e
    · subst j
      simp [hl, hr]
    · have hf : j.val ≠ e.val := fun hv => hj (Subtype.ext hv)
      have hh := hcut j.val j.property hf
      simp [hj, hh]
  have hzero := congrArg (fun vec : V → ℚ => ∑ a ∈ u, vec a) hz
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Finset.sum_const_zero] at hzero
  rw [Finset.sum_comm] at hzero
  simpa only [← Finset.mul_sum, cut_edge, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', ite_eq_left he] using hzero

theorem forest_card_le_of_span [Fintype V] {G : LabelledGraph V E} (s : Finset E)
    (hs : G.Forest (· ∈ s)) {J : Type} [Fintype J] (ref : J → V → ℚ)
    (hspan : ∀ e ∈ s, incidence G e ∈ Submodule.span ℚ (Set.range ref)) :
    s.card ≤ Fintype.card J := by
  have hli := forest_linearIndependent hs
  rw [← Fintype.card_coe, ← finrank_span_eq_card hli]
  refine (Submodule.finrank_mono (Submodule.span_le.mpr ?_)).trans (finrank_range_le_card ref)
  rintro _ ⟨e, rfl⟩
  exact hspan e e.property

theorem forest_card_le_of_reference [Fintype V] {G : LabelledGraph V E} (s : Finset E)
    (hs : G.Forest (· ∈ s)) (ref : List (V × V))
    (hpath : ∀ e ∈ s, Reach (fun u v => (u, v) ∈ ref ∨ (v, u) ∈ ref) (G.ends e).1 (G.ends e).2) :
    s.card ≤ ref.length := by
  let vectors (i : Fin ref.length) : V → ℚ := edgeVector (ref.get i).1 (ref.get i).2
  rw [← Fintype.card_fin ref.length]
  refine forest_card_le_of_span s hs vectors (fun e he => ?_)
  refine edgeVector_mem_of_reach _ ?_ (hpath e he)
  intro u v huv
  have hmem (a b : V) (h : (a, b) ∈ ref) : edgeVector a b ∈ Submodule.span ℚ (Set.range vectors) := by
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp h
    exact Submodule.subset_span ⟨i, by dsimp only [vectors]; rw [hi]⟩
  rcases huv with h | h
  · exact hmem u v h
  · rw [edgeVector_reverse v u]
    exact Submodule.neg_mem _ (hmem v u h)

theorem forest_card_lt_vertices [Fintype V] {G : LabelledGraph V E} (s : Finset E)
    (hs : G.Forest (· ∈ s)) (v₀ : V) : s.card + 1 ≤ Fintype.card V := by
  classical
  let ref : Finset V := Finset.univ.erase v₀
  let edges := ref.toList.map (v₀, ·)
  have hreach (v : V) : Reach (fun a b => (a, b) ∈ edges ∨ (b, a) ∈ edges) v₀ v := by
    by_cases hv : v = v₀
    · subst v
      exact .refl
    · apply Reach.edge
      exact Or.inl (List.mem_map.mpr ⟨v, by simp [ref, hv], rfl⟩)
  have hcard := forest_card_le_of_reference s hs edges (fun e _ =>
    ((hreach (G.ends e).1).reverse (fun h => h.symm)).trans (hreach (G.ends e).2))
  have helen : edges.length + 1 = Fintype.card V := by
    simpa [edges, ref] using (Finset.card_erase_add_one (Finset.mem_univ v₀))
  omega

end Incidence

end Journal.Forests
