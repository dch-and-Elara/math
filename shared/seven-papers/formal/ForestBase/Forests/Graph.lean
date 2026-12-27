import Std

namespace Journal.Forests

/-- Endpoints of the edges on a fixed common set of labels. -/
structure LabelledGraph (V E : Type) where
  ends : E → V × V

inductive Reach {V : Type} (adj : V → V → Prop) (start : V) : V → Prop
  | refl : Reach adj start start
  | tail {u v} : Reach adj start u → adj u v → Reach adj start v

namespace Reach

theorem edge {adj : V → V → Prop} (h : adj u v) : Reach adj u v := .tail .refl h

theorem trans {adj : V → V → Prop} (h : Reach adj u v) (h' : Reach adj v w) :
    Reach adj u w := by
  induction h' with
  | refl => exact h
  | tail _ he ih => exact ih.tail he

theorem reverse {adj : V → V → Prop} (symm : ∀ {a b}, adj a b → adj b a)
    (h : Reach adj u v) : Reach adj v u := by
  induction h with
  | refl => exact .refl
  | tail _ he ih => exact (edge (symm he)).trans ih

theorem map {adj : V → V → Prop} {adj' : W → W → Prop} (f : V → W)
    (hf : ∀ {a b}, adj a b → adj' (f a) (f b)) (h : Reach adj u v) :
    Reach adj' (f u) (f v) := by
  induction h with
  | refl => exact .refl
  | tail _ he ih => exact ih.tail (hf he)

theorem invariant {adj : V → V → Prop} (p : V → Prop)
    (hp : ∀ {a b}, adj a b → (p a ↔ p b)) (h : Reach adj u v) : p u ↔ p v := by
  induction h with
  | refl => exact Iff.rfl
  | tail _ he ih => exact ih.trans (hp he)

end Reach

namespace LabelledGraph

variable {V W E F : Type}

def Adj (G : LabelledGraph V E) (s : E → Prop) (u v : V) : Prop :=
  ∃ e, s e ∧ ((G.ends e).1 = u ∧ (G.ends e).2 = v ∨
              (G.ends e).1 = v ∧ (G.ends e).2 = u)

def Simple (G : LabelledGraph V E) : Prop :=
  (∀ e, (G.ends e).1 ≠ (G.ends e).2) ∧
  (∀ e f, (G.ends e = G.ends f ∨ G.ends e = Prod.swap (G.ends f)) → e = f)

/-- Each selected edge is a bridge of the selected subgraph.
Deleting only that label also detects a loop or a cycle of two parallel edges. -/
def Forest (G : LabelledGraph V E) (s : E → Prop) : Prop :=
  ∀ e, s e → ¬ Reach (G.Adj (fun f => s f ∧ f ≠ e)) (G.ends e).1 (G.ends e).2

def On (G : LabelledGraph V E) (alive : V → Prop) (u v : V) : Prop :=
  G.Adj (fun _ => True) u v ∧ alive u ∧ alive v

def ConnectedOn (G : LabelledGraph V E) (alive : V → Prop) : Prop :=
  ∀ u v, alive u → alive v → Reach (G.On alive) u v

def TwoConnected (G : LabelledGraph V E) : Prop :=
  (∃ a b c : V, a ≠ b ∧ a ≠ c ∧ b ≠ c) ∧
  G.ConnectedOn (fun _ => True) ∧ ∀ z, G.ConnectedOn (· ≠ z)

def CommonForest (G : LabelledGraph V E) (H : LabelledGraph W E) (s : E → Prop) : Prop :=
  G.Forest s ∧ H.Forest s

def Colouring (G : LabelledGraph V E) (H : LabelledGraph W E) (n : Nat) : Prop :=
  ∃ col : E → Fin n, ∀ i, G.CommonForest H (fun e => col e = i)

/-- An attained integer optimum, with empty classes allowed in a colouring. -/
def ExactColouring (G : LabelledGraph V E) (H : LabelledGraph W E) (n : Nat) : Prop :=
  G.Colouring H n ∧ ∀ m, G.Colouring H m → n ≤ m

theorem adj_symm {G : LabelledGraph V E} {s u v} (h : G.Adj s u v) : G.Adj s v u := by
  obtain ⟨e, he, huv⟩ := h
  exact ⟨e, he, huv.symm⟩

theorem on_symm {G : LabelledGraph V E} {alive u v} (h : G.On alive u v) : G.On alive v u :=
  ⟨adj_symm h.1, h.2.2, h.2.1⟩

theorem on_edge (G : LabelledGraph V E) {alive : V → Prop} (e : E)
    (hu : alive (G.ends e).1) (hv : alive (G.ends e).2) :
    Reach (G.On alive) (G.ends e).1 (G.ends e).2 :=
  Reach.edge ⟨⟨e, trivial, Or.inl ⟨rfl, rfl⟩⟩, hu, hv⟩

theorem connectedOn_of_hub {G : LabelledGraph V E} {alive : V → Prop} (hub : V)
    (h : ∀ v, alive v → Reach (G.On alive) v hub) : G.ConnectedOn alive :=
  fun u v hu hv => (h u hu).trans ((h v hv).reverse on_symm)

theorem forest_mono {G : LabelledGraph V E} {s t : E → Prop} (h : G.Forest t)
    (hst : ∀ e, s e → t e) : G.Forest s := by
  intro e he hp
  apply h e (hst e he)
  exact hp.map id (fun ⟨f, ⟨hf, hne⟩, hends⟩ => ⟨f, ⟨hst f hf, hne⟩, hends⟩)

theorem commonForest_mono {G : LabelledGraph V E} {H : LabelledGraph W E} {s t : E → Prop}
    (h : G.CommonForest H t) (hst : ∀ e, s e → t e) : G.CommonForest H s :=
  ⟨forest_mono h.1 hst, forest_mono h.2 hst⟩

/-- Pull a forest back along a label-preserving vertex map, allowing vertex identifications. -/
theorem forest_of_map {G : LabelledGraph V E} {H : LabelledGraph W F} {s : E → Prop}
    {t : F → Prop} (vmap : V → W) (emap : E → F)
    (hi : ∀ a b, s a → s b → emap a = emap b → a = b)
    (hend : ∀ e, H.ends (emap e) = Prod.map vmap vmap (G.ends e))
    (hs : ∀ e, s e → t (emap e)) (hh : H.Forest t) : G.Forest s := by
  intro e he hp
  apply hh (emap e) (hs e he)
  rw [hend]
  change Reach (H.Adj (fun f => t f ∧ f ≠ emap e))
    (vmap (G.ends e).1) (vmap (G.ends e).2)
  apply hp.map vmap
  rintro _ _ ⟨f, ⟨hf, hne⟩, hab | hab⟩
  · refine ⟨emap f, ⟨hs f hf, fun h => hne (hi f e hf he h)⟩, Or.inl ?_⟩
    rw [hend]
    exact ⟨congrArg vmap hab.1, congrArg vmap hab.2⟩
  · refine ⟨emap f, ⟨hs f hf, fun h => hne (hi f e hf he h)⟩, Or.inr ?_⟩
    rw [hend]
    exact ⟨congrArg vmap hab.1, congrArg vmap hab.2⟩

/-- A cut separating the endpoints of an edge certifies that the edge is a bridge. -/
theorem forest_iff_cuts {G : LabelledGraph V E} {s : E → Prop} :
    G.Forest s ↔ ∀ e, s e → ∃ p : V → Prop, p (G.ends e).1 ∧ ¬ p (G.ends e).2 ∧
      ∀ f, s f → f ≠ e → (p (G.ends f).1 ↔ p (G.ends f).2) := by
  constructor
  · intro h e he
    let p := Reach (G.Adj (fun f => s f ∧ f ≠ e)) (G.ends e).1
    refine ⟨p, .refl, h e he, ?_⟩
    intro f hf hne
    have hstep : G.Adj (fun f => s f ∧ f ≠ e) (G.ends f).1 (G.ends f).2 :=
      ⟨f, ⟨hf, hne⟩, Or.inl ⟨rfl, rfl⟩⟩
    exact ⟨fun hp => hp.tail hstep, fun hp => hp.tail (adj_symm hstep)⟩
  · intro h e he hp
    obtain ⟨p, hleft, hright, hp'⟩ := h e he
    exact hright ((hp.invariant p (by
      rintro a b ⟨f, ⟨hf, hne⟩, hab | hab⟩ <;>
        obtain ⟨rfl, rfl⟩ := hab
      · exact hp' f hf hne
      · exact (hp' f hf hne).symm)).mp hleft)

theorem colouring_pad {G : LabelledGraph V E} {H : LabelledGraph W E} {m n : Nat}
    (h : G.Colouring H m) (hmn : m ≤ n) : G.Colouring H n := by
  obtain ⟨col, hcol⟩ := h
  let pad (i : Fin m) : Fin n := ⟨i.val, Nat.lt_of_lt_of_le i.isLt hmn⟩
  refine ⟨fun e => pad (col e), ?_⟩
  intro i
  by_cases hi : i.val < m
  · apply commonForest_mono (hcol ⟨i.val, hi⟩)
    intro e he
    have hv := congrArg (@Fin.val n) he
    exact Fin.ext hv
  · constructor <;> intro e he <;> exact (hi ((congrArg (@Fin.val n) he) ▸ (col e).isLt)).elim

end LabelledGraph
end Journal.Forests
