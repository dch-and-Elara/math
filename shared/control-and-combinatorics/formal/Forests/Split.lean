import Forests.Graph

namespace Journal.Forests

open LabelledGraph

/-- Each group identifies an opposite pair by its spoke's private vertex.
Index zero is its opposite triangle edge, and the positive indices are spoke copies. -/
abbrev BlockLabel (k : Nat) := Fin 3 × Fin k
abbrev SplitLabel (k t : Nat) := Fin t × BlockLabel k
abbrev SplitVertex (k t : Nat) := Fin k ⊕ (Fin t × Fin 3)

def nextLeaf (i : Fin 3) : Fin 3 := ⟨(i.val + 1) % 3, by omega⟩
def prevLeaf (i : Fin 3) : Fin 3 := ⟨(i.val + 2) % 3, by omega⟩

theorem triangle_distinct : ∀ i : Fin 3, nextLeaf i ≠ prevLeaf i := by decide

theorem triangle_pair_unique : ∀ i j : Fin 3,
    (nextLeaf i = nextLeaf j ∧ prevLeaf i = prevLeaf j ∨
     nextLeaf i = prevLeaf j ∧ prevLeaf i = nextLeaf j) → i = j := by decide

theorem triangle_complete : ∀ i j : Fin 3, i ≠ j → ∃ q : Fin 3,
    nextLeaf q = i ∧ prevLeaf q = j ∨ nextLeaf q = j ∧ prevLeaf q = i := by decide

/-- Zero-based form of the manuscript's excluded-root sequence `(1,2,1)`. -/
def omittedRoot (i : Fin 3) : Nat := if i.val = 1 then 1 else 0

def spokeRoot (i : Fin 3) (j : Fin k) : Fin k :=
  if j.val ≤ omittedRoot i then ⟨j.val - 1, by have := j.isLt; omega⟩ else j

theorem omitted_lt_two (i : Fin 3) : omittedRoot i < 2 := by
  unfold omittedRoot
  split <;> omega

theorem spokeRoot_injective (i : Fin 3) {j j' : Fin k} (hj : j.val ≠ 0)
    (hj' : j'.val ≠ 0) (h : spokeRoot i j = spokeRoot i j') : j = j' := by
  have hv := congrArg Fin.val h
  apply Fin.ext
  by_cases ha : j.val ≤ omittedRoot i <;> by_cases hb : j'.val ≤ omittedRoot i <;>
    simp only [spokeRoot, ha, hb, ite_true, ite_false] at hv <;> omega

theorem spokeRoot_surjective (hk : 2 ≤ k) (i : Fin 3) (r : Fin k) (hr : r.val ≠ omittedRoot i) :
    ∃ j : Fin k, j.val ≠ 0 ∧ spokeRoot i j = r := by
  have hbound := r.isLt
  have hi := omitted_lt_two i
  by_cases hsmall : r.val < omittedRoot i
  · let j : Fin k := ⟨r.val + 1, by omega⟩
    refine ⟨j, by simp [j], ?_⟩
    apply Fin.ext
    simp [spokeRoot, j, show r.val + 1 ≤ omittedRoot i by omega]
  · refine ⟨r, by omega, ?_⟩
    simp [spokeRoot, show ¬ r.val ≤ omittedRoot i by omega]

def splitG (k t : Nat) : LabelledGraph (SplitVertex k t) (SplitLabel k t) where
  ends e :=
    let (b, i, j) := e
    if j.val = 0 then (.inr (b, nextLeaf i), .inr (b, prevLeaf i))
    else (.inr (b, i), .inl (spokeRoot i j))

/-- In each opposite pair use the copy index itself to assign the `k` roots. -/
def splitH (k t : Nat) : LabelledGraph (SplitVertex k t) (SplitLabel k t) where
  ends e := (.inr (e.1, e.2.1), .inl e.2.2)

def blockG (k : Nat) : LabelledGraph (Option (Fin 3)) (BlockLabel k) where
  ends e := if e.2.val = 0 then (some (nextLeaf e.1), some (prevLeaf e.1))
    else (some e.1, none)

def blockH (k : Nat) : LabelledGraph (Option (Fin 3)) (BlockLabel k) where
  ends e := (some e.1, none)

theorem splitG_simple (k t : Nat) : (splitG k t).Simple := by
  constructor
  · rintro ⟨b, i, j⟩
    by_cases hj : j.val = 0
    · simp [splitG, hj, triangle_distinct]
    · simp [splitG, hj]
  · rintro ⟨b, i, j⟩ ⟨b', i', j'⟩ h
    by_cases hj : j.val = 0 <;> by_cases hj' : j'.val = 0
    · simp [splitG, hj, hj', Prod.swap, Prod.mk.injEq] at h
      have hb : b = b' := h.elim (fun h => h.1.1) (fun h => h.1.1)
      have hi : i = i' := triangle_pair_unique i i'
        (h.elim (fun h => Or.inl ⟨h.1.2, h.2.2⟩) (fun h => Or.inr ⟨h.1.2, h.2.2⟩))
      have hcopy : j = j' := Fin.ext (hj.trans hj'.symm)
      simp [hb, hi, hcopy]
    · simp [splitG, hj, hj', Prod.swap] at h
    · simp [splitG, hj, hj', Prod.swap] at h
    · simp [splitG, hj, hj', Prod.swap, Prod.mk.injEq] at h
      obtain ⟨⟨rfl, rfl⟩, hr⟩ := h
      rw [spokeRoot_injective i hj hj' hr]

theorem splitH_simple (k t : Nat) : (splitH k t).Simple := by
  constructor
  · rintro ⟨b, i, j⟩
    simp [splitH]
  · rintro ⟨b, i, j⟩ ⟨b', i', j'⟩ h
    simpa [splitH, Prod.swap, Prod.mk.injEq, and_assoc] using h

theorem splitH_bipartite (k t : Nat) (u v : SplitVertex k t) :
    (splitH k t).Adj (fun _ => True) u v ↔
    (∃ r b, u = Sum.inl r ∧ v = Sum.inr b) ∨
    (∃ r b, v = Sum.inl r ∧ u = Sum.inr b) := by
  constructor
  · rintro ⟨⟨b, i, r⟩, _, h | h⟩
    · exact Or.inr ⟨r, (b, i), h.2.symm, h.1.symm⟩
    · exact Or.inl ⟨r, (b, i), h.2.symm, h.1.symm⟩
  · rintro (⟨r, ⟨b, i⟩, rfl, rfl⟩ | ⟨r, ⟨b, i⟩, rfl, rfl⟩)
    · exact ⟨(b, i, r), trivial, Or.inr ⟨rfl, rfl⟩⟩
    · exact ⟨(b, i, r), trivial, Or.inl ⟨rfl, rfl⟩⟩

section Connectivity

variable {k t : Nat} {alive : SplitVertex k t → Prop}

theorem splitG_triangle (hk : 2 ≤ k) (b : Fin t) (i j : Fin 3)
    (hi : alive (.inr (b, i))) (hj : alive (.inr (b, j))) :
    Reach ((splitG k t).On alive) (.inr (b, i)) (.inr (b, j)) := by
  by_cases h : i = j
  · subst j
    exact .refl
  obtain ⟨q, hq | hq⟩ := triangle_complete i j h
  · exact Reach.edge ⟨⟨(b, q, ⟨0, by omega⟩), trivial,
      Or.inl (by simp [splitG, hq.1, hq.2])⟩, hi, hj⟩
  · exact Reach.edge ⟨⟨(b, q, ⟨0, by omega⟩), trivial,
      Or.inr (by simp [splitG, hq.1, hq.2])⟩, hi, hj⟩

theorem splitG_spoke (hk : 2 ≤ k) (b : Fin t) (i : Fin 3) (r : Fin k)
    (h : r.val ≠ omittedRoot i) (hi : alive (.inr (b, i))) (hr : alive (.inl r)) :
    Reach ((splitG k t).On alive) (.inr (b, i)) (.inl r) := by
  obtain ⟨j, hj, he⟩ := spokeRoot_surjective hk i r h
  exact Reach.edge ⟨⟨(b, i, j), trivial, Or.inl (by simp [splitG, hj, he])⟩, hi, hr⟩

private theorem root_has_neighbour (r : Fin k) : ∃ i : Fin 3, r.val ≠ omittedRoot i := by
  by_cases h : r.val = 0
  · exact ⟨1, by simp [omittedRoot, h]⟩
  · exact ⟨0, by simpa [omittedRoot] using h⟩

private theorem leaf_has_neighbour (hk : 2 ≤ k) (i : Fin 3) :
    ∃ r : Fin k, r.val ≠ omittedRoot i := by
  by_cases h : i.val = 1
  · exact ⟨⟨0, by omega⟩, by simp [omittedRoot, h]⟩
  · exact ⟨⟨1, by omega⟩, by simp [omittedRoot, h]⟩

private theorem splitG_root_path (hk : 2 ≤ k) (b : Fin t)
    (hb : ∀ i, alive (.inr (b, i))) (r s : Fin k) (hr : alive (.inl r))
    (hs : alive (.inl s)) : Reach ((splitG k t).On alive) (.inl r) (.inl s) := by
  obtain ⟨i, hi⟩ := root_has_neighbour r
  obtain ⟨j, hj⟩ := root_has_neighbour s
  exact ((splitG_spoke hk b i r hi (hb i) hr).reverse on_symm).trans
    ((splitG_triangle hk b i j (hb i) (hb j)).trans (splitG_spoke hk b j s hj (hb j) hs))

private theorem splitG_connected_all_triangles (hk : 2 ≤ k) (b₀ : Fin t) (r₀ : Fin k)
    (hr₀ : alive (.inl r₀)) (htri : ∀ b i, alive (.inr (b, i))) : (splitG k t).ConnectedOn alive := by
  apply connectedOn_of_hub (Sum.inl r₀)
  rintro (r | ⟨b, i⟩) hv
  · exact splitG_root_path hk b₀ (htri b₀) r r₀ hv hr₀
  · obtain ⟨j, hj⟩ := root_has_neighbour r₀
    exact (splitG_triangle hk b i j hv (htri b j)).trans
      (splitG_spoke hk b j r₀ hj (htri b j) hr₀)

theorem splitG_twoConnected (hk : 2 ≤ k) (ht : 2 ≤ t) : (splitG k t).TwoConnected := by
  let r₀ : Fin k := ⟨0, by omega⟩
  let r₁ : Fin k := ⟨1, by omega⟩
  let b₀ : Fin t := ⟨0, by omega⟩
  let b₁ : Fin t := ⟨1, by omega⟩
  refine ⟨⟨.inl r₀, .inl r₁, .inr (b₀, 0), by simp [r₀, r₁], by simp, by simp⟩,
    splitG_connected_all_triangles hk b₀ r₀ trivial (fun _ _ => trivial), ?_⟩
  rintro (r | ⟨b, i⟩)
  · by_cases h : r₀ = r
    · subst r
      exact splitG_connected_all_triangles hk b₀ r₁ (by simp [r₀, r₁]) (by simp)
    · exact splitG_connected_all_triangles hk b₀ r₀ (by simpa using h) (by simp)
  · let fresh := if b₀ = b then b₁ else b₀
    have hf : fresh ≠ b := by
      dsimp [fresh]
      split <;> rename_i h
      · rw [← h]
        simp [b₀, b₁]
      · exact h
    have htri : ∀ j : Fin 3, (Sum.inr (fresh, j) : SplitVertex k t) ≠ .inr (b, i) := by
      intro j h
      exact hf (congrArg Prod.fst (Sum.inr.inj h))
    apply connectedOn_of_hub (Sum.inl r₀)
    rintro (r | ⟨c, j⟩) hv
    · exact splitG_root_path hk fresh htri r r₀ hv (by simp)
    · obtain ⟨r, hr⟩ := leaf_has_neighbour hk j
      exact (splitG_spoke hk c j r hr hv (by simp)).trans
        (splitG_root_path hk fresh htri r r₀ (by simp) (by simp))

private theorem splitH_connected (r : Fin k) (b : Fin t × Fin 3)
    (hr : alive (.inl r)) (hb : alive (.inr b)) : (splitH k t).ConnectedOn alive := by
  apply connectedOn_of_hub (Sum.inl r)
  have edge (c : Fin t × Fin 3) (s : Fin k) (hc : alive (.inr c)) (hs : alive (.inl s)) :
      Reach ((splitH k t).On alive) (.inr c) (.inl s) :=
    (splitH k t).on_edge (c.1, c.2, s) hc hs
  rintro (s | c) hv
  · exact ((edge b s hb hv).reverse on_symm).trans (edge b r hb hr)
  · exact edge c r hv hr

theorem splitH_twoConnected (hk : 2 ≤ k) (ht : 1 ≤ t) : (splitH k t).TwoConnected := by
  let r₀ : Fin k := ⟨0, by omega⟩
  let r₁ : Fin k := ⟨1, by omega⟩
  let b₀ : Fin t := ⟨0, by omega⟩
  refine ⟨⟨.inl r₀, .inl r₁, .inr (b₀, 0), by simp [r₀, r₁], by simp, by simp⟩,
    splitH_connected r₀ (b₀, 0) trivial trivial, ?_⟩
  rintro (r | ⟨b, i⟩)
  · by_cases h : r₀ = r
    · subst r
      exact splitH_connected r₁ (b₀, 0) (by simp [r₀, r₁]) (by simp)
    · exact splitH_connected r₀ (b₀, 0) (by simpa using h) (by simp)
  · by_cases h : (0 : Fin 3) = i
    · subst i
      exact splitH_connected r₀ (b₀, 1) (by simp) (by simp)
    · exact splitH_connected r₀ (b₀, 0) (by simp) (by simp [h])

end Connectivity

end Journal.Forests
