import Blocks.Graphs

namespace Journal.Blocks

open Journal.Forests

def Support.leader (s : Support) (v : Vertex) : Vertex :=
  if s.connected v .v4 then .v4
  else if s.connected v .v1 then .v1
  else if s.connected v .v2 then .v2 else .v3

private def leaderCheck (s : Support) : Bool :=
  edgeTypes.all fun e => !s.has e || decide (s.leader e.ends.1 = s.leader e.ends.2)

set_option maxRecDepth 4096 in
private theorem leaderCheck_true (s : Support) : leaderCheck s = true := by
  rcases s with ⟨a, b, c, d, e, f⟩
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide

theorem Support.leader_edge (s : Support) (e : EdgeType) (h : s.has e) :
    s.leader e.ends.1 = s.leader e.ends.2 := by
  have hm : e ∈ edgeTypes := by cases e <;> simp [edgeTypes]
  have hl := List.all_eq_true.mp (leaderCheck_true s) e hm
  simpa [h] using hl

theorem Support.leader_root (s : Support) : s.leader .v4 = .v4 := by
  have h : s.connected .v4 .v4 := by
    apply List.any_eq_true.mpr
    refine ⟨.v4, by simp [vertices], Bool.and_eq_true_iff.mpr ⟨?_, ?_⟩⟩
    · simp [Support.step]
    · apply List.any_eq_true.mpr
      refine ⟨.v4, by simp [vertices], ?_⟩
      simp [Support.step]
  simp [Support.leader, h]

private def leadersCheck (s : Support) : Bool :=
  vertices.all fun v => decide (s.leader (s.leader v) = s.leader v)

set_option maxRecDepth 4096 in
private theorem leadersCheck_true (s : Support) : leadersCheck s = true := by
  rcases s with ⟨a, b, c, d, e, f⟩
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide

theorem Support.leader_idem (s : Support) (v : Vertex) : s.leader (s.leader v) = s.leader v := by
  have hm : v ∈ vertices := by cases v <;> simp [vertices]
  exact of_decide_eq_true (List.all_eq_true.mp (leadersCheck_true s) v hm)

def forestPrivate : Fin 3 → Vertex := fun i =>
  if i.val = 0 then .v1 else if i.val = 1 then .v2 else .v3

def forestDecode : Option (Fin 3) → Vertex
  | some i => forestPrivate i
  | none => .v4

@[simp] theorem forestDecode_forestVertex (v : Vertex) : forestDecode (forestVertex v) = v := by
  cases v <;> rfl

@[simp] theorem forestVertex_forestDecode (v : Option (Fin 3)) :
    forestVertex (forestDecode v) = v := by
  cases v with
  | none => rfl
  | some i => revert i; decide

def leaderKeep (s : Support) (i : Fin 3) : Bool :=
  decide (s.leader (forestPrivate i) ≠ forestPrivate i)

set_option maxRecDepth 4096 in
theorem Support.rank_eq_keep (s : Support) :
    s.rank = sumFin (fun i => if leaderKeep s i then 1 else 0) := by
  rcases s with ⟨a, b, c, d, e, f⟩
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide

/-- Make the three occupied bundles of H into the simple spokes of a K4 support. -/
def hSupport (n : Counts) : Support :=
  ⟨false, false, false, decide (0 < matchingSize n .j1),
    decide (0 < matchingSize n .j2), decide (0 < matchingSize n .j3)⟩

theorem hRank_eq_rank (n : Counts) : hRank n = (hSupport n).rank := by
  unfold hRank hSupport
  generalize decide (0 < matchingSize n .j1) = a at *
  generalize decide (0 < matchingSize n .j2) = b at *
  generalize decide (0 < matchingSize n .j3) = c at *
  cases a <;> cases b <;> cases c <;> rfl

theorem colourCounts_pos_of_colour {k m : Nat} (colour : Label k → Fin m)
    (c : Fin m) (e : Label k) (h : colour e = c) :
    0 < colourCounts colour c e.1 := by
  apply sumFin_pos_of_pos _ e.2
  simp [indicator, h]

theorem matchingSize_pos_of_colour {k m : Nat} (colour : Label k → Fin m)
    (c : Fin m) (e : Label k) (h : colour e = c) :
    0 < matchingSize (colourCounts colour c) e.1.matching := by
  have hp := colourCounts_pos_of_colour colour c e h
  rcases e with ⟨edge, j⟩
  cases edge <;> simp only [EdgeType.matching, matchingSize] <;> dsimp only at hp <;> omega

theorem Support.g_ends_leader {k m : Nat} (colour : Label k → Fin m)
    (c : Fin m) (e : Label k) (h : colour e = c) :
    let s := Support.ofCounts (colourCounts colour c)
    s.leader (gEnds e).1 = s.leader (gEnds e).2 := by
  apply Support.leader_edge
  simp [colourCounts_pos_of_colour colour c e h]

private def spokeType : Matching → EdgeType
  | .j1 => .e34
  | .j2 => .e24
  | .j3 => .e14

private theorem spoke_ends (j : Matching) :
    (spokeType j).ends = (forestPrivate (forestGroup j), .v4) := by
  cases j <;> rfl

private theorem hSupport_spoke (n : Counts) (j : Matching) :
    (hSupport n).has (spokeType j) = decide (0 < matchingSize n j) := by
  cases j <;> rfl

theorem Support.h_ends_leader {k m : Nat} (colour : Label k → Fin m)
    (c : Fin m) (e : Label k) (h : colour e = c) :
    let s := hSupport (colourCounts colour c)
    s.leader (forestPrivate (forestGroup e.1.matching)) = s.leader .v4 := by
  let j := e.1.matching
  let s := hSupport (colourCounts colour c)
  have hs : s.has (spokeType j) := by
    rw [hSupport_spoke]
    exact decide_eq_true (matchingSize_pos_of_colour colour c e h)
  have he := s.leader_edge (spokeType j) hs
  rwa [spoke_ends] at he

#print axioms Journal.Blocks.Support.leader_edge
#print axioms Journal.Blocks.Support.rank_eq_keep
#print axioms Journal.Blocks.hRank_eq_rank

end Journal.Blocks
