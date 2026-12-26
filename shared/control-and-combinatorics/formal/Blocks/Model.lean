import Std

namespace Journal.Blocks

inductive Vertex where
  | v1 | v2 | v3 | v4
  deriving DecidableEq, BEq, Repr

inductive EdgeType where
  | e12 | e13 | e23 | e34 | e24 | e14
  deriving DecidableEq, BEq, Repr

inductive Matching where
  | j1 | j2 | j3
  deriving DecidableEq, BEq, Repr

def vertices : List Vertex := [.v1, .v2, .v3, .v4]

def edgeTypes : List EdgeType := [.e12, .e13, .e23, .e34, .e24, .e14]

def EdgeType.ends : EdgeType → Vertex × Vertex
  | .e12 => (.v1, .v2)
  | .e13 => (.v1, .v3)
  | .e23 => (.v2, .v3)
  | .e34 => (.v3, .v4)
  | .e24 => (.v2, .v4)
  | .e14 => (.v1, .v4)

def EdgeType.incident (e : EdgeType) (v : Vertex) : Bool :=
  decide (v = e.ends.1 ∨ v = e.ends.2)

def EdgeType.joins (e : EdgeType) (u v : Vertex) : Bool :=
  decide ((u, v) = e.ends ∨ (v, u) = e.ends)

def EdgeType.matching : EdgeType → Matching
  | .e12 | .e34 => .j1
  | .e13 | .e24 => .j2
  | .e23 | .e14 => .j3

def multiplicity (k : Nat) : EdgeType → Nat
  | .e12 | .e13 | .e23 => 1
  | .e34 | .e24 | .e14 => k - 1

/-- Every copy, including each parallel copy, has its own label. -/
abbrev Label (k : Nat) := (e : EdgeType) × Fin (multiplicity k e)

/-- Endpoints in the two contracted graphs. The second graph's centre is none. -/
def gEnds {k : Nat} (label : Label k) : Vertex × Vertex := label.1.ends

def hEnds {k : Nat} (label : Label k) : Option Matching × Option Matching :=
  (none, some label.1.matching)

abbrev Counts := EdgeType → Nat

def size (n : Counts) : Nat :=
  n .e12 + n .e13 + n .e23 + n .e34 + n .e24 + n .e14

def matchingSize (n : Counts) : Matching → Nat
  | .j1 => n .e12 + n .e34
  | .j2 => n .e13 + n .e24
  | .j3 => n .e23 + n .e14

private def unit (b : Bool) : Nat := if b then 1 else 0

structure Support where
  e12 : Bool
  e13 : Bool
  e23 : Bool
  e34 : Bool
  e24 : Bool
  e14 : Bool
  deriving DecidableEq, Repr

def Support.ofFn (f : EdgeType → Bool) : Support :=
  ⟨f .e12, f .e13, f .e23, f .e34, f .e24, f .e14⟩

def Support.has (s : Support) : EdgeType → Bool
  | .e12 => s.e12
  | .e13 => s.e13
  | .e23 => s.e23
  | .e34 => s.e34
  | .e24 => s.e24
  | .e14 => s.e14

def Support.counts (s : Support) : Counts := fun e => unit (s.has e)

def Support.ofCounts (n : Counts) : Support := .ofFn fun e => decide (0 < n e)

@[simp] theorem Support.has_ofCounts (n : Counts) (e : EdgeType) :
    (Support.ofCounts n).has e = decide (0 < n e) := by
  cases e <;> rfl

def Support.adj (s : Support) (u v : Vertex) : Bool :=
  edgeTypes.any fun e => s.has e && e.joins u v

def Support.step (s : Support) (u v : Vertex) : Bool :=
  decide (u = v) || s.adj u v

/-- Reflexive adjacency in three steps, hence paths of length at most three. -/
def Support.connected (s : Support) (u v : Vertex) : Bool :=
  vertices.any fun x =>
    s.step u x && vertices.any fun y => s.step x y && s.step y v

/-- Each component has exactly one first vertex in this fixed ordering. -/
def Support.components (s : Support) : Nat :=
  1 + unit (!s.connected .v2 .v1)
    + unit (!(s.connected .v3 .v1 || s.connected .v3 .v2))
    + unit (!(s.connected .v4 .v1 || s.connected .v4 .v2 || s.connected .v4 .v3))

def Support.triangle (s : Support) : Bool :=
  (s.e12 && s.e13 && s.e23) || (s.e12 && s.e14 && s.e24)
    || (s.e13 && s.e14 && s.e34) || (s.e23 && s.e24 && s.e34)

/-- A K4 support with at least three edges has rank three unless it is a triangle. -/
def Support.rank (s : Support) : Nat :=
  let edges := size s.counts
  if edges ≤ 2 then edges else if edges = 3 && s.triangle then 2 else 3

set_option maxRecDepth 4096 in
theorem Support.rank_eq_components (s : Support) : s.rank = 4 - s.components := by
  rcases s with ⟨a, b, c, d, e, f⟩
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide

theorem Support.rank_le_three (s : Support) : s.rank ≤ 3 := by
  dsimp only [Support.rank]
  split <;> first | omega | split <;> omega

theorem Support.rank_le_size (s : Support) : s.rank ≤ size s.counts := by
  dsimp only [Support.rank]
  split <;> first | omega | split <;> omega

def Support.star (v : Vertex) : Support := .ofFn fun e => e.incident v

def Support.starCenter (s : Support) : Option Vertex :=
  vertices.find? fun v => decide (s = .star v)

theorem Support.starCenter_eq_some_iff (s : Support) (v : Vertex) :
    s.starCenter = some v ↔ s = .star v := by
  constructor
  · intro h
    have := List.find?_some h
    simpa using this
  · intro h
    subst s
    cases v <;> rfl

def Support.path (a b c d : Vertex) : Support :=
  .ofFn fun e => e.joins a b || e.joins b c || e.joins c d

/-- Representatives of all twelve undirected Hamilton paths in K4. -/
def pathVertices : List (Vertex × Vertex × Vertex × Vertex) :=
  [(.v1, .v3, .v4, .v2), (.v1, .v4, .v3, .v2),
   (.v1, .v2, .v4, .v3), (.v1, .v4, .v2, .v3),
   (.v1, .v2, .v3, .v4), (.v1, .v3, .v2, .v4),
   (.v2, .v1, .v4, .v3), (.v2, .v4, .v1, .v3),
   (.v2, .v1, .v3, .v4), (.v2, .v3, .v1, .v4),
   (.v3, .v1, .v2, .v4), (.v3, .v2, .v1, .v4)]

def Support.isPath (s : Support) : Bool :=
  pathVertices.any fun (a, b, c, d) => decide (s = Support.path a b c d)

theorem pathVertices_nodup (a b c d : Vertex) (h : (a, b, c, d) ∈ pathVertices) :
    [a, b, c, d].Nodup := by
  simp [pathVertices] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h <;>
    rcases h with ⟨rfl, rfl, rfl, rfl⟩ <;> decide

theorem Support.path_witness {s : Support} (h : s.isPath) :
    ∃ a b c d : Vertex, [a, b, c, d].Nodup ∧ s = .path a b c d := by
  obtain ⟨⟨a, b, c, d⟩, hw, hs⟩ := List.any_eq_true.mp h
  exact ⟨a, b, c, d, pathVertices_nodup a b c d hw, of_decide_eq_true hs⟩

theorem Support.star_or_path (s : Support) :
    size s.counts = 3 → s.rank = 3 → s.starCenter.isSome || s.isPath := by
  rcases s with ⟨a, b, c, d, e, f⟩
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide

def gRank (n : Counts) : Nat := (Support.ofCounts n).rank

/-- H is a star with three bundles of parallel edges. -/
def hRank (n : Counts) : Nat :=
  unit (decide (0 < matchingSize n .j1))
    + unit (decide (0 < matchingSize n .j2))
    + unit (decide (0 < matchingSize n .j3))

def gNullity (n : Counts) : Nat := size n - gRank n

def hNullity (n : Counts) : Nat := size n - hRank n

theorem Support.star_matchingSize (v : Vertex) (j : Matching) :
    matchingSize (Support.star v).counts j = 1 := by
  cases v <;> cases j <;> decide

theorem Support.path_defect (s : Support) (h : s.isPath) :
    (matchingSize s.counts .j1 = 0 ∨ matchingSize s.counts .j2 = 0 ∨
      matchingSize s.counts .j3 = 0) ∧ hNullity s.counts = 1 := by
  rcases s with ⟨a, b, c, d, e, f⟩
  revert h
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide

theorem Support.path_not_star (s : Support) (hp : s.isPath) (v : Vertex) :
    s.starCenter ≠ some v := by
  intro hv
  have he := (s.starCenter_eq_some_iff v).mp hv
  obtain ⟨hm, _⟩ := s.path_defect hp
  subst s
  simp [Support.star_matchingSize] at hm

theorem Support.counts_le (n : Counts) (e : EdgeType) :
    (Support.ofCounts n).counts e ≤ n e := by
  simp only [Support.counts, Support.has_ofCounts, unit, decide_eq_true_eq]
  split <;> omega

theorem size_support_le (n : Counts) : size (Support.ofCounts n).counts ≤ size n := by
  have a := Support.counts_le n .e12
  have b := Support.counts_le n .e13
  have c := Support.counts_le n .e23
  have d := Support.counts_le n .e34
  have e := Support.counts_le n .e24
  have f := Support.counts_le n .e14
  unfold size
  omega

theorem counts_eq_support_of_size_eq (n : Counts)
    (h : size n = size (Support.ofCounts n).counts) :
    n = (Support.ofCounts n).counts := by
  have a := Support.counts_le n .e12
  have b := Support.counts_le n .e13
  have c := Support.counts_le n .e23
  have d := Support.counts_le n .e34
  have e := Support.counts_le n .e24
  have f := Support.counts_le n .e14
  unfold size at h
  funext edge
  cases edge <;> omega

theorem gRank_le_size (n : Counts) : gRank n ≤ size n :=
  Nat.le_trans (Support.rank_le_size _) (size_support_le n)

theorem hRank_le_size (n : Counts) : hRank n ≤ size n := by
  have h (j : Matching) : unit (decide (0 < matchingSize n j)) ≤ matchingSize n j := by
    simp only [unit, decide_eq_true_eq]
    split <;> omega
  have h1 := h .j1
  have h2 := h .j2
  have h3 := h .j3
  simp only [hRank, matchingSize, size] at h1 h2 h3 ⊢
  omega

theorem size_le_three_of_gNullity_eq_zero (n : Counts) (h : gNullity n = 0) :
    size n ≤ 3 := by
  have hr := (Support.ofCounts n).rank_le_three
  change gRank n ≤ 3 at hr
  unfold gNullity at h
  omega

theorem forest_of_size_three (n : Counts) (hsize : size n = 3)
    (hforest : gNullity n = 0) :
    n = (Support.ofCounts n).counts ∧
      ((Support.ofCounts n).starCenter.isSome || (Support.ofCounts n).isPath) := by
  have hrle := gRank_le_size n
  have hle := size_support_le n
  have hrl := (Support.ofCounts n).rank_le_size
  change gRank n ≤ size (Support.ofCounts n).counts at hrl
  unfold gNullity at hforest
  have hr : gRank n = 3 := by omega
  have hs : size (Support.ofCounts n).counts = 3 := by omega
  exact ⟨counts_eq_support_of_size_eq n (hsize.trans hs.symm),
    (Support.ofCounts n).star_or_path hs hr⟩

#print axioms Journal.Blocks.Support.rank_eq_components
#print axioms Journal.Blocks.Support.path_witness
#print axioms Journal.Blocks.forest_of_size_three
#print axioms Journal.Blocks.Support.path_defect

end Journal.Blocks
