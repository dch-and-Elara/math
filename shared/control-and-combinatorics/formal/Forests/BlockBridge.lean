import Forests.Colouring
import Forests.Incidence
import Blocks.Damage
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.DeriveFintype

namespace Journal.Forests

open LabelledGraph BigOperators

local instance : Fintype Blocks.EdgeType := derive_fintype% _

def blockLabelFrom (hk : 2 ≤ k) (e : Blocks.Label k) : BlockLabel k :=
  match e with
  | ⟨.e12, _⟩ => (2, ⟨0, by omega⟩)
  | ⟨.e13, _⟩ => (1, ⟨0, by omega⟩)
  | ⟨.e23, _⟩ => (0, ⟨0, by omega⟩)
  | ⟨.e34, j⟩ => (2, ⟨j.val + 1, by have hj := j.isLt; change j.val < k - 1 at hj; omega⟩)
  | ⟨.e24, j⟩ => (1, ⟨j.val + 1, by have hj := j.isLt; change j.val < k - 1 at hj; omega⟩)
  | ⟨.e14, j⟩ => (0, ⟨j.val + 1, by have hj := j.isLt; change j.val < k - 1 at hj; omega⟩)

theorem blockLabelFrom_injective (hk : 2 ≤ k) : Function.Injective (blockLabelFrom hk) := by
  rintro ⟨e, i⟩ ⟨f, j⟩ h
  have hfst := congrArg Prod.fst h
  have hsnd := congrArg (fun u : BlockLabel k => u.2.val) h
  cases e <;> cases f <;> simp [blockLabelFrom] at hfst hsnd <;>
    have hi := i.isLt <;> have hj := j.isLt <;>
    simp only [Blocks.multiplicity] at hi hj <;>
    congr 1 <;> exact Fin.ext (by omega)

private def gLocalVertex (r : Fin k) (b : Fin t) : Blocks.Vertex → SplitVertex k t
  | .v1 => .inr (b, 0)
  | .v2 => .inr (b, 1)
  | .v3 => .inr (b, 2)
  | .v4 => .inl r

private def hLocalVertex (r : Fin k) (b : Fin t) : Option Blocks.Matching → SplitVertex k t
  | none => .inl r
  | some .j1 => .inr (b, 2)
  | some .j2 => .inr (b, 1)
  | some .j3 => .inr (b, 0)

private def refG (s : Blocks.Support) : List (Blocks.Vertex × Blocks.Vertex) :=
  Blocks.vertices.filterMap fun v =>
    (Blocks.vertices.find? (s.connected v)).bind fun u => if u = v then none else some (u, v)

private theorem refG_length (s : Blocks.Support) : (refG s).length = s.rank := by
  rcases s with ⟨a, b, c, d, e, f⟩
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide

private def hitsHub (s : Blocks.Support) (v u : Blocks.Vertex) : Bool :=
  v == u || (refG s).any (fun p => (u == p.1) && (v == p.2))

set_option maxHeartbeats 2000000 in
private theorem refG_hub_check (s : Blocks.Support) (e : Blocks.EdgeType) : s.has e →
    Blocks.vertices.any (fun u => hitsHub s e.ends.1 u && hitsHub s e.ends.2 u) := by
  rcases s with ⟨a, b, c, d, f, g⟩
  cases a <;> cases b <;> cases c <;> cases d <;> cases f <;> cases g <;> cases e <;> decide

private theorem refG_common_hub (s : Blocks.Support) (e : Blocks.EdgeType) (he : s.has e) :
    ∃ u : Blocks.Vertex, (e.ends.1 = u ∨ (u, e.ends.1) ∈ refG s) ∧
      (e.ends.2 = u ∨ (u, e.ends.2) ∈ refG s) := by
  obtain ⟨u, _, hu⟩ := List.any_eq_true.mp (refG_hub_check s e he)
  have sound (v : Blocks.Vertex) (hv : hitsHub s v u) : v = u ∨ (u, v) ∈ refG s := by
    have beq_ok (a b : Blocks.Vertex) : (a == b) = true → a = b := by cases a <;> cases b <;> decide
    rcases Bool.or_eq_true_iff.mp hv with h | h
    · exact Or.inl (beq_ok v u h)
    · apply Or.inr
      obtain ⟨x, hx, hi⟩ := List.any_eq_true.mp h
      obtain ⟨a, b⟩ := x
      have hab : (u == a) = true ∧ (v == b) = true := Bool.and_eq_true_iff.mp hi
      rwa [beq_ok u a hab.1, beq_ok v b hab.2]
  exact ⟨u, sound _ (Bool.and_eq_true_iff.mp hu).1, sound _ (Bool.and_eq_true_iff.mp hu).2⟩

private def matchings : List Blocks.Matching := [.j1, .j2, .j3]

private def refH (n : Blocks.Counts) : List (Option Blocks.Matching × Option Blocks.Matching) :=
  (matchings.filter fun j => decide (0 < Blocks.matchingSize n j)).map fun j => (none, some j)

private theorem hRank_three_terms (n : Blocks.Counts) : Blocks.hRank n =
    (if 0 < Blocks.matchingSize n .j1 then 1 else 0) +
    (if 0 < Blocks.matchingSize n .j2 then 1 else 0) +
    (if 0 < Blocks.matchingSize n .j3 then 1 else 0) := by
  unfold Blocks.hRank
  change ((if decide (0 < Blocks.matchingSize n .j1) = true then 1 else 0) : Nat) +
    (if decide (0 < Blocks.matchingSize n .j2) = true then 1 else 0) +
    (if decide (0 < Blocks.matchingSize n .j3) = true then 1 else 0) = _
  simp

private theorem refH_length (n : Blocks.Counts) : (refH n).length = Blocks.hRank n := by
  rw [hRank_three_terms]
  unfold refH matchings
  simp only [List.length_map]
  by_cases h₁ : 0 < Blocks.matchingSize n .j1 <;>
    by_cases h₂ : 0 < Blocks.matchingSize n .j2 <;>
    by_cases h₃ : 0 < Blocks.matchingSize n .j3 <;>
    simp [h₁, h₂, h₃]

private theorem refH_has {n : Blocks.Counts} (e : Blocks.EdgeType) (he : 0 < n e) :
    (none, some e.matching) ∈ refH n := by
  refine List.mem_map.mpr ⟨e.matching, List.mem_filter.mpr ⟨?_, ?_⟩, rfl⟩
  · cases e <;> simp [Blocks.EdgeType.matching, matchings]
  · apply decide_eq_true
    cases e <;> simp only [Blocks.EdgeType.matching, Blocks.matchingSize] <;> omega

private def rootsReference (k : Nat) (hk : 2 ≤ k) (t : Nat) : List (SplitVertex k t × SplitVertex k t) :=
  List.ofFn (fun i : Fin (k - 1) => (.inl ⟨0, by omega⟩, .inl ⟨i.val + 1, by have := i.isLt; omega⟩))

private def condense (hk : 2 ≤ k) : SplitVertex k t → SplitVertex k t
  | .inl _ => .inl ⟨0, by omega⟩
  | .inr v => .inr v

private theorem condense_path (hk : 2 ≤ k) (ref : List (SplitVertex k t × SplitVertex k t))
    (v : SplitVertex k t) :
    Reach (fun a b => (a, b) ∈ rootsReference k hk t ++ ref ∨ (b, a) ∈ rootsReference k hk t ++ ref)
      (condense hk v) v := by
  rcases v with r | w
  · by_cases h : r.val = 0
    · have hr : r = ⟨0, by omega⟩ := Fin.ext h
      rw [hr]
      exact .refl
    · refine Reach.edge (Or.inl (List.mem_append_left _ ?_))
      refine List.mem_ofFn.mpr ⟨⟨r.val - 1, by have := r.isLt; omega⟩, ?_⟩
      congr 1
      exact congrArg Sum.inl (Fin.ext (by change r.val - 1 + 1 = r.val; omega))
  · exact .refl

private def withBlocks (hk : 2 ≤ k) (lift : Fin t → A → SplitVertex k t)
    (refs : Fin t → List (A × A)) : List (SplitVertex k t × SplitVertex k t) :=
  rootsReference k hk t ++ (List.ofFn fun b => (refs b).map (Prod.map (lift b) (lift b))).flatten

private theorem withBlocks_length (hk : 2 ≤ k) (lift : Fin t → A → SplitVertex k t)
    (refs : Fin t → List (A × A)) :
    (withBlocks hk lift refs).length = (k - 1) + Blocks.sumFin (fun b => (refs b).length) := by
  simp [withBlocks, rootsReference, List.length_flatten, Blocks.sumFin, Function.comp_def]

private theorem withBlocks_path (hk : 2 ≤ k) (lift : Fin t → A → SplitVertex k t)
    (refs : Fin t → List (A × A)) {b a a'} (hp : Reach (fun u v => (u, v) ∈ refs b ∨ (v, u) ∈ refs b) a a') :
    Reach (fun u v => (u, v) ∈ withBlocks hk lift refs ∨ (v, u) ∈ withBlocks hk lift refs)
      (lift b a) (lift b a') := by
  apply hp.map (lift b)
  intro u v h
  have hmem (x y : A) (he : (x, y) ∈ refs b) : (lift b x, lift b y) ∈ withBlocks hk lift refs := by
    apply List.mem_append_right
    apply List.mem_flatten.mpr
    exact ⟨_, List.mem_ofFn.mpr ⟨b, rfl⟩, List.mem_map.mpr ⟨(x, y), he, rfl⟩⟩
  exact h.elim (fun h => Or.inl (hmem u v h)) (fun h => Or.inr (hmem v u h))

private def recolour (hk : 2 ≤ k) (col : SplitLabel k t → Fin k) : Blocks.BlockColouring k t :=
  fun b e => col (b, blockLabelFrom hk e)

private theorem colourCounts_pos (col : Blocks.Label k → Fin k) (e : Blocks.Label k)
    {c : Fin k} (he : col e = c) : 0 < Blocks.colourCounts col c e.1 := by
  apply Blocks.sumFin_pos_of_pos _ e.2
  simp [Blocks.indicator, he]

private theorem sumFin_eq_sum (f : Fin t → Nat) : Blocks.sumFin f = ∑ i, f i := by
  simp [Blocks.sumFin, List.sum_ofFn]

private theorem size_eq_sum_types (f : Blocks.Counts) : Blocks.size f = ∑ i, f i := by
  change _ = ∑ i ∈ ({.e12, .e13, .e23, .e34, .e24, .e14} : Finset Blocks.EdgeType), f i
  simp [Blocks.size, add_assoc]

private noncomputable def chosenLabels (colour : Blocks.BlockColouring k t) (c : Fin k) :
    Finset (Fin t × Blocks.Label k) := by
  classical
  exact Finset.univ.filter fun e => colour e.1 e.2 = c

private theorem mem_chosenLabels (colour : Blocks.BlockColouring k t) (c : Fin k) (e : Fin t × Blocks.Label k) :
    e ∈ chosenLabels colour c ↔ colour e.1 e.2 = c := by
  classical
  simp [chosenLabels]

private theorem card_chosenLabels (colour : Blocks.BlockColouring k t) (c : Fin k) :
    (chosenLabels colour c).card = Blocks.sumFin (fun b => Blocks.size (Blocks.colourCounts (colour b) c)) := by
  classical
  simp only [chosenLabels, Finset.card_filter, Fintype.sum_prod_type, sumFin_eq_sum, size_eq_sum_types,
    Fintype.sum_sigma, Blocks.colourCounts, Blocks.indicator, eq_comm]

private def reindexed (hk : 2 ≤ k) (K : LabelledGraph (SplitVertex k t) (SplitLabel k t)) :
    LabelledGraph (SplitVertex k t) (Fin t × Blocks.Label k) where
  ends e := K.ends (e.1, blockLabelFrom hk e.2)

private theorem reindexed_forest (hk : 2 ≤ k) {K : LabelledGraph (SplitVertex k t) (SplitLabel k t)}
    {col : SplitLabel k t → Fin k} {c : Fin k} (hf : K.Forest (fun e => col e = c)) :
    (reindexed hk K).Forest (· ∈ chosenLabels (recolour hk col) c) := by
  refine forest_of_map id (fun e => (e.1, blockLabelFrom hk e.2)) ?_ (fun _ => rfl) ?_ hf
  · intro a b _ _ h
    exact Prod.ext (congrArg (fun p : SplitLabel k t => p.1) h)
      (blockLabelFrom_injective hk (congrArg (fun p : SplitLabel k t => p.2) h))
  · intro e he
    exact (mem_chosenLabels _ _ _).mp he

private theorem blockG_ends_condense (hk : 2 ≤ k) (b : Fin t) (e : Blocks.Label k) :
    let r : Fin k := ⟨0, by omega⟩
    let ends := Prod.map (condense hk) (condense hk) ((reindexed hk (splitG k t)).ends (b, e))
    let localEnds := Prod.map (gLocalVertex r b) (gLocalVertex r b) (Blocks.gEnds e)
    ends = localEnds ∨ ends = localEnds.swap := by
  obtain ⟨e, j⟩ := e
  cases e <;> simp [reindexed, splitG, nextLeaf, prevLeaf, Blocks.gEnds, Blocks.EdgeType.ends,
    condense, blockLabelFrom, gLocalVertex, Prod.swap]

private theorem blockH_ends_condense (hk : 2 ≤ k) (b : Fin t) (e : Blocks.Label k) :
    let r : Fin k := ⟨0, by omega⟩
    Prod.map (condense hk) (condense hk) ((reindexed hk (splitH k t)).ends (b, e)) =
    (Prod.map (hLocalVertex r b) (hLocalVertex r b) (Blocks.hEnds e)).swap := by
  obtain ⟨e, j⟩ := e
  cases e <;> rfl

private theorem sumFin_sub_of_le {f g : Fin t → Nat} (h : ∀ b, g b ≤ f b) :
    Blocks.sumFin (fun b => f b - g b) + Blocks.sumFin g = Blocks.sumFin f := by
  rw [← Blocks.sumFin_add]
  exact Blocks.sumFin_congr fun b => Nat.sub_add_cancel (h b)

private theorem budget_of_reference (hk : 2 ≤ k) (col : SplitLabel k t → Fin k) (c : Fin k)
    {K : LabelledGraph (SplitVertex k t) (SplitLabel k t)} (hforest : K.Forest (fun e => col e = c))
    (lift : Fin t → A → SplitVertex k t) (refs : Fin t → List (A × A))
    (hlocal : ∀ b e, recolour hk col b e = c →
      let uv := (reindexed hk K).ends (b, e)
      Reach (fun u v => (u, v) ∈ withBlocks hk lift refs ∨ (v, u) ∈ withBlocks hk lift refs)
        (condense hk uv.1) (condense hk uv.2)) :
    (Blocks.sumFin (fun b => Blocks.size (Blocks.colourCounts (recolour hk col b) c))) ≤
      (k - 1) + Blocks.sumFin (fun b => (refs b).length) := by
  classical
  rw [← card_chosenLabels, ← withBlocks_length hk lift refs]
  refine forest_card_le_of_reference _ (reindexed_forest hk hforest) _ ?_
  rintro ⟨b, e⟩ he
  let uv := (reindexed hk K).ends (b, e)
  have hl := condense_path hk ((List.ofFn fun b => (refs b).map (Prod.map (lift b) (lift b))).flatten) uv.1
  have hr := condense_path hk ((List.ofFn fun b => (refs b).map (Prod.map (lift b) (lift b))).flatten) uv.2
  exact (hl.reverse (fun h => h.symm)).trans
    ((hlocal b e ((mem_chosenLabels _ _ _).mp he)).trans hr)

theorem splitG_graph_budget (hk : 2 ≤ k) {col : SplitLabel k t → Fin k} {c : Fin k}
    (hf : (splitG k t).Forest (fun e => col e = c)) :
    Blocks.sumFin (fun b => Blocks.gNullity (Blocks.colourCounts (recolour hk col b) c)) ≤ k - 1 := by
  let n b := Blocks.colourCounts (recolour hk col b) c
  let refs b := refG (Blocks.Support.ofCounts (n b))
  let lift := gLocalVertex (k := k) (t := t) ⟨0, by omega⟩
  have hbound := budget_of_reference hk col c hf lift refs (by
    intro b e he
    have hs : (Blocks.Support.ofCounts (n b)).has e.1 := by
      rw [Blocks.Support.has_ofCounts]
      exact decide_eq_true (colourCounts_pos (recolour hk col b) e he)
    obtain ⟨v, hl, hr⟩ := refG_common_hub _ _ hs
    have path (w : Blocks.Vertex) (hw : w = v ∨ (v, w) ∈ refs b) :
        Reach (fun x y => (x, y) ∈ refs b ∨ (y, x) ∈ refs b) v w := by
      rcases hw with rfl | hw
      · exact .refl
      · exact Reach.edge (Or.inl hw)
    have hp := withBlocks_path hk lift refs (((path _ hl).reverse (fun h => h.symm)).trans (path _ hr))
    have hu := blockG_ends_condense hk b e
    change Reach _ (Prod.map (condense hk) (condense hk) ((reindexed hk (splitG k t)).ends (b, e))).1
      (Prod.map (condense hk) (condense hk) ((reindexed hk (splitG k t)).ends (b, e))).2
    rcases hu with hu | hu
    · rw [hu]; exact hp
    · rw [hu]; exact hp.reverse (fun h => h.symm))
  have hsum := sumFin_sub_of_le (f := fun b => Blocks.size (n b)) (g := fun b => Blocks.gRank (n b))
    (fun b => Blocks.gRank_le_size (n b))
  have hlen : Blocks.sumFin (fun b => (refs b).length) = Blocks.sumFin (fun b => Blocks.gRank (n b)) :=
    Blocks.sumFin_congr (fun b => refG_length _)
  rw [hlen] at hbound
  change Blocks.sumFin (fun b => Blocks.size (n b)) ≤ (k - 1) + _ at hbound
  change Blocks.sumFin (fun b => Blocks.size (n b) - Blocks.gRank (n b)) ≤ k - 1
  omega

private theorem hRank_le_size (n : Blocks.Counts) : Blocks.hRank n ≤ Blocks.size n := by
  rw [hRank_three_terms]
  simp only [Blocks.size, Blocks.matchingSize]
  have indicator_le (x : Nat) : (if 0 < x then 1 else 0) ≤ x := by split <;> omega
  have h₁ := indicator_le (n .e12 + n .e34)
  have h₂ := indicator_le (n .e13 + n .e24)
  have h₃ := indicator_le (n .e23 + n .e14)
  exact (Nat.add_le_add (Nat.add_le_add h₁ h₂) h₃).trans (by omega)

theorem splitH_matching_budget (hk : 2 ≤ k) {col : SplitLabel k t → Fin k} {c : Fin k}
    (hf : (splitH k t).Forest (fun e => col e = c)) :
    Blocks.sumFin (fun b => Blocks.hNullity (Blocks.colourCounts (recolour hk col b) c)) ≤ k - 1 := by
  let n b := Blocks.colourCounts (recolour hk col b) c
  let refs b := refH (n b)
  let lift := hLocalVertex (k := k) (t := t) ⟨0, by omega⟩
  have hbound := budget_of_reference hk col c hf lift refs (by
    intro b e he
    have hpair := refH_has e.1 (colourCounts_pos (recolour hk col b) e he)
    have hp := withBlocks_path hk lift refs (b := b) (Reach.edge (Or.inr hpair))
    have hu := blockH_ends_condense hk b e
    change Reach _ (Prod.map (condense hk) (condense hk) ((reindexed hk (splitH k t)).ends (b, e))).1
      (Prod.map (condense hk) (condense hk) ((reindexed hk (splitH k t)).ends (b, e))).2
    rw [hu]; exact hp)
  have hsum := sumFin_sub_of_le (f := fun b => Blocks.size (n b)) (g := fun b => Blocks.hRank (n b))
    (fun b => hRank_le_size (n b))
  have hlen : Blocks.sumFin (fun b => (refs b).length) = Blocks.sumFin (fun b => Blocks.hRank (n b)) :=
    Blocks.sumFin_congr (fun b => refH_length _)
  rw [hlen] at hbound
  change Blocks.sumFin (fun b => Blocks.size (n b)) ≤ (k - 1) + _ at hbound
  change Blocks.sumFin (fun b => Blocks.size (n b) - Blocks.hRank (n b)) ≤ k - 1
  omega

theorem split_common_lower (hk : 2 ≤ k) (ht : 3 * k * (k - 1) / 2 < t) :
    ¬ (splitG k t).Colouring (splitH k t) k := by
  rintro ⟨col, hc⟩
  exact Blocks.no_colouring_with_root_budgets hk ht (recolour hk col)
    (fun c => splitG_graph_budget hk (hc c).1) (fun c => splitH_matching_budget hk (hc c).2)

theorem split_exactColouring (hk : 2 ≤ k) (ht : 3 * k * (k - 1) / 2 < t) :
    (splitG k t).ExactColouring (splitH k t) (k + 1) := by
  refine ⟨split_common_upper hk t, ?_⟩
  intro m hm
  by_cases h : m ≤ k
  · exact (split_common_lower hk ht (colouring_pad hm h)).elim
  · omega

end Journal.Forests
