import Design.Main

namespace Journal.Forests

open LabelledGraph Finset
open scoped Classical

/-- When a forest has full possible size, any two vertices are connected.
Otherwise the components of one vertex and their complement have two
separate reference stars, which would save one edge. -/
theorem forest_full_connected {V E : Type} [Fintype V] [DecidableEq V]
    {G : LabelledGraph V E} (s : Finset E)
    (hf : G.Forest (· ∈ s)) (hn : s.card + 1 = Fintype.card V) (u v : V) :
    Reach (G.Adj (· ∈ s)) u v := by
  by_contra hv
  have huv : v ≠ u := by rintro rfl; exact hv .refl
  let p := Reach (G.Adj (· ∈ s)) u
  let root (w : V) := if p w then u else v
  let rest := (univ.erase u).erase v
  let edges := rest.toList.map (fun w => (root w,w))
  let adj := fun a b => (a,b) ∈ edges ∨ (b,a) ∈ edges
  have hr (w : V) : Reach adj (root w) w := by
    by_cases h : w = u
    · subst w
      rw [show root u = u by simp [root, show p u from .refl]]
      exact .refl
    by_cases g : w = v
    · subst w
      rw [show root v = v by simp [root, show ¬p v from hv]]
      exact .refl
    exact Reach.edge (Or.inl (List.mem_map.mpr ⟨w, by simp [rest,h,g], rfl⟩))
  have hcard := forest_card_le_of_reference s hf edges (by
    intro e he
    have ha : G.Adj (· ∈ s) (G.ends e).1 (G.ends e).2 := ⟨e,he,Or.inl ⟨rfl,rfl⟩⟩
    have hp : p (G.ends e).1 ↔ p (G.ends e).2 :=
      ⟨fun h => h.tail ha, fun h => h.tail (adj_symm ha)⟩
    have hroots : root (G.ends e).1 = root (G.ends e).2 := by simp only [root,hp]
    have h1 := (hr (G.ends e).1).reverse (fun h => h.symm)
    rw [hroots] at h1
    exact h1.trans (hr _))
  have hl : edges.length = rest.card := by simp [edges]
  have h1 := card_erase_add_one (mem_univ u)
  have h2 : rest.card + 1 = (univ.erase u).card :=
    card_erase_add_one (mem_erase.mpr ⟨huv,mem_univ _⟩)
  rw [card_univ] at h1
  omega

/-- Proposition 4, including the tree assertion for every single round. -/
theorem uniform_spanning_trees {k t : ℕ} (hk : 2 ≤ k) (ht : 3 * k * (k - 1) / 2 < t) :
    ∃ s : Rounds k t → SplitLabel k t → Prop,
      (∀ x, (splitG k t).CommonForest (splitH k t) (s x)) ∧
      (∀ e, ∑ x, (if s x e then 1 else 0 : ℕ) = 2 * (3 * t + k - 1)) ∧
      ∀ x u v, Reach ((splitG k t).Adj (s x)) u v ∧ Reach ((splitH k t).Adj (s x)) u v := by
  obtain ⟨s,hs,hm⟩ := uniform_split hk ht
  let F := fun x => univ.filter (s x)
  have he (x : Rounds k t) : (fun e => e ∈ F x) = s x := by ext e; simp [F]
  let n := 3*t+k-1
  have hu (x : Rounds k t) : (F x).card ≤ n := by
    apply split_forest_card_le hk (K := splitG k t)
    rw [he]; exact (hs x).1
  have htot : (∑ x, (F x).card) = ∑ _ : Rounds k t, n := by
    have hx (x : Rounds k t) : (F x).card = ∑ e, if s x e then 1 else 0 := by
      simp [F]
    simp_rw [hx]
    rw [sum_comm]
    simp_rw [hm]
    rw [sum_const, sum_const, card_univ, card_univ, card_splitLabel]
    simp only [Rounds, Fintype.card_prod, Fintype.card_fin, smul_eq_mul, n]
    ring
  refine ⟨s,hs,hm,fun x u v => ?_⟩
  have hx : (F x).card = n := by
    by_contra! hh
    have h := sum_lt_sum (s := univ) (f := fun i => (F i).card) (g := fun _ => n)
      (fun i _ => hu i) ⟨x,mem_univ x,lt_of_le_of_ne (hu x) hh⟩
    exact h.ne htot
  have hsize : (F x).card + 1 = Fintype.card (SplitVertex k t) := by
    rw [hx,(split_result hk ht).vertices]
    dsimp [n]
    omega
  have h := hs x
  rw [← he x] at h ⊢
  exact ⟨forest_full_connected _ h.1 hsize u v, forest_full_connected _ h.2 hsize u v⟩

#print axioms uniform_spanning_trees
end Journal.Forests

