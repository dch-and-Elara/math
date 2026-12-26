import Blocks.ForestBudget
import Forests.Colouring
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

namespace Journal.Blocks

open Journal.Forests
open scoped BigOperators

private theorem sumFin_eq_sum {n : Nat} (f : Fin n → Nat) : sumFin f = ∑ i, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [sumFin_succ, Fin.sum_univ_succ, ih]

private instance : Fintype EdgeType :=
  Fintype.ofList edgeTypes (by intro e; cases e <;> simp [edgeTypes])

private theorem sum_edgeTypes (f : EdgeType → Nat) : ∑ e, f e = size f := by
  change (edgeTypes.toFinset.sum f) = size f
  simp [edgeTypes, size, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
    Nat.add_comm, Nat.add_left_comm]

noncomputable def copyEquiv {k : Nat} (hk : 2 ≤ k) : Label k ≃ BlockLabel k :=
  Equiv.ofBijective (copyToForest hk)
    ⟨fun _ _ => copyToForest_injective hk, copyToForest_surjective hk⟩

private theorem card_selected {k t : Nat} (hk : 2 ≤ k) (colour : SplitLabel k t → Fin k)
    (c : Fin k) :
    Fintype.card {e // colour e = c} =
      sumFin (fun b => size (colourCounts (fromSplitColouring hk colour b) c)) := by
  rw [Fintype.card_subtype, Finset.card_filter]
  rw [Fintype.sum_prod_type, sumFin_eq_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [← (copyEquiv hk).sum_comp (fun f : BlockLabel k => if colour (b, f) = c then 1 else 0)]
  rw [Fintype.sum_sigma]
  rw [sum_edgeTypes]
  apply congrArg size
  funext e
  simp only [colourCounts, sumFin_eq_sum, fromSplitColouring, indicator]
  apply Finset.sum_congr rfl
  intro j _
  change (if colour (b, copyToForest hk ⟨e, j⟩) = c then 1 else 0) =
    (if c = colour (b, copyToForest hk ⟨e, j⟩) then 1 else 0)
  by_cases h : colour (b, copyToForest hk ⟨e, j⟩) = c
  · simp [h]
  · simp [h, Ne.symm h]

private def place {k t : Nat} (root : Fin k) (b : Fin t) : Option (Fin 3) → SplitVertex k t
  | none => .inl root
  | some i => .inr (b, i)

def splitRep {k t : Nat} (root : Fin k) (s : Fin t → Support) : SplitVertex k t → SplitVertex k t
  | .inl _ => .inl root
  | .inr (b, i) => place root b (forestVertex ((s b).leader (forestPrivate i)))

private theorem rep_card {k t : Nat} (root : Fin k) (s : Fin t → Support) :
    Fintype.card {v // splitRep root s v ≠ v} = (k - 1) + sumFin (fun b => (s b).rank) := by
  classical
  rw [Fintype.card_subtype, Finset.card_filter, Fintype.sum_sum_type]
  have hroot : (∑ i : Fin k, if (splitRep root s (.inl i)) ≠ .inl i then 1 else 0) =
      k - 1 := by
    calc
      _ = ∑ i : Fin k, if i ≠ root then 1 else 0 := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases h : i = root
        · simp [splitRep, h]
        · simp [splitRep, h, Ne.symm h]
      _ = k - 1 := by
        rw [← Finset.card_filter, ← Fintype.card_subtype]
        simp
  rw [hroot]
  congr 1
  rw [Fintype.sum_prod_type, sumFin_eq_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [(s b).rank_eq_keep, sumFin_eq_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hrep : splitRep root s (.inr (b, i)) = .inr (b, i) ↔
      (s b).leader (forestPrivate i) = forestPrivate i := by
    have hdec : forestVertex (forestPrivate i) = some i := forestVertex_forestDecode (.some i)
    have heq (v : Option (Fin 3)) : place root b v = .inr (b, i) ↔ v = some i := by
      cases v <;> simp [place]
    change place root b (forestVertex _) = _ ↔ _
    rw [heq, ← hdec]
    constructor
    · intro h
      simpa only [forestDecode_forestVertex] using congrArg forestDecode h
    · exact congrArg forestVertex
  simp [leaderKeep, hrep]

private theorem rep_ends_g {k t : Nat} (root : Fin k) (s : Fin t → Support)
    (b : Fin t) (f : BlockLabel k) :
    let f' (v : Option (Fin 3)) := place root b (forestVertex ((s b).leader (forestDecode v)))
    Prod.map (splitRep root s) (splitRep root s) ((splitG k t).ends (b, f)) =
      Prod.map f' f' ((blockG k).ends f) := by
  rcases f with ⟨i, j⟩
  by_cases hj : j.val = 0 <;>
    simp [splitRep, splitG, blockG, place, forestDecode, Support.leader_root, forestVertex, hj]

private theorem rep_ends_h {k t : Nat} (root : Fin k) (s : Fin t → Support)
    (b : Fin t) (f : BlockLabel k) :
    let f' (v : Option (Fin 3)) := place root b (forestVertex ((s b).leader (forestDecode v)))
    Prod.map (splitRep root s) (splitRep root s) ((splitH k t).ends (b, f)) =
      Prod.map f' f' ((blockH k).ends f) := by
  rcases f with ⟨i, j⟩
  simp [splitRep, splitH, blockH, place, forestDecode, Support.leader_root, forestVertex]

private theorem representatives_g {k t : Nat} (hk : 2 ≤ k) (root : Fin k)
    (colour : SplitLabel k t → Fin k) (c : Fin k) (e : SplitLabel k t) (he : colour e = c) :
    let s (b : Fin t) := Support.ofCounts (colourCounts (fromSplitColouring hk colour b) c)
    splitRep root s ((splitG k t).ends e).1 = splitRep root s ((splitG k t).ends e).2 := by
  dsimp only
  let s (b : Fin t) := Support.ofCounts (colourCounts (fromSplitColouring hk colour b) c)
  rcases e with ⟨b, f⟩
  obtain ⟨label, rfl⟩ := copyToForest_surjective hk f
  have hl := Support.g_ends_leader (fromSplitColouring hk colour b) c label he
  change (Prod.map (splitRep root s) (splitRep root s)
    ((splitG k t).ends (b, copyToForest hk label))).1 =
    (Prod.map (splitRep root s) (splitRep root s)
      ((splitG k t).ends (b, copyToForest hk label))).2
  rw [rep_ends_g]
  obtain ha | ha := blockG_ends hk label
  · rw [ha]
    simp only [Prod.map, forestDecode_forestVertex]
    exact congrArg (fun v => place root b (forestVertex v)) hl
  · rw [ha]
    simp only [Prod.map, Prod.swap, forestDecode_forestVertex]
    exact congrArg (fun v => place root b (forestVertex v)) hl.symm

private theorem representatives_h {k t : Nat} (hk : 2 ≤ k) (root : Fin k)
    (colour : SplitLabel k t → Fin k) (c : Fin k) (e : SplitLabel k t) (he : colour e = c) :
    let s (b : Fin t) := hSupport (colourCounts (fromSplitColouring hk colour b) c)
    splitRep root s ((splitH k t).ends e).1 = splitRep root s ((splitH k t).ends e).2 := by
  dsimp only
  let s (b : Fin t) := hSupport (colourCounts (fromSplitColouring hk colour b) c)
  rcases e with ⟨b, f⟩
  obtain ⟨label, rfl⟩ := copyToForest_surjective hk f
  have hl := Support.h_ends_leader (fromSplitColouring hk colour b) c label he
  change (Prod.map (splitRep root s) (splitRep root s)
    ((splitH k t).ends (b, copyToForest hk label))).1 =
    (Prod.map (splitRep root s) (splitRep root s)
      ((splitH k t).ends (b, copyToForest hk label))).2
  rw [rep_ends_h]
  rw [blockH_ends]
  exact congrArg (fun v => place root b (forestVertex v)) hl

private theorem nullity_budget {t a : Nat} (n : Fin t → Counts) (rank : Counts → Nat)
    (hle : ∀ b, rank (n b) ≤ size (n b))
    (hcard : sumFin (fun b => size (n b)) ≤ a + sumFin (fun b => rank (n b))) :
    sumFin (fun b => size (n b) - rank (n b)) ≤ a := by
  have h : sumFin (fun b => size (n b)) =
      sumFin (fun b => (size (n b) - rank (n b)) + rank (n b)) := by
    apply sumFin_congr
    intro b
    have := hle b
    omega
  rw [h, sumFin_add] at hcard
  omega

theorem splitG_root_budget {k t : Nat} (hk : 2 ≤ k) (colour : SplitLabel k t → Fin k)
    (c : Fin k) (hf : (splitG k t).Forest (fun e => colour e = c)) :
    sumFin (fun b => gNullity (colourCounts (fromSplitColouring hk colour b) c)) ≤ k - 1 := by
  let root : Fin k := ⟨0, by omega⟩
  have hcard := forest_card_le_nonrepresentatives (splitG k t) _ hf _
    (representatives_g hk root colour c)
  rw [card_selected hk colour c, rep_card] at hcard
  exact nullity_budget _ gRank (fun _ => gRank_le_size _) hcard

theorem splitH_root_budget {k t : Nat} (hk : 2 ≤ k) (colour : SplitLabel k t → Fin k)
    (c : Fin k) (hf : (splitH k t).Forest (fun e => colour e = c)) :
    sumFin (fun b => hNullity (colourCounts (fromSplitColouring hk colour b) c)) ≤ k - 1 := by
  let root : Fin k := ⟨0, by omega⟩
  have hcard := forest_card_le_nonrepresentatives (splitH k t) _ hf _
    (representatives_h hk root colour c)
  rw [card_selected hk colour c, rep_card] at hcard
  exact nullity_budget _ hRank (fun _ => hRank_le_size _) (by simpa only [hRank_eq_rank] using hcard)

theorem split_no_common_k {k t : Nat} (hk : 2 ≤ k) (ht : 3 * k * (k - 1) / 2 < t) :
    ¬ (splitG k t).Colouring (splitH k t) k := by
  rintro ⟨colour, hc⟩
  exact no_colouring_with_root_budgets hk ht (fromSplitColouring hk colour)
    (fun c => splitG_root_budget hk colour c (hc c).1)
    (fun c => splitH_root_budget hk colour c (hc c).2)

theorem split_exact_common (k t : Nat) (hk : 2 ≤ k) (ht : 3 * k * (k - 1) / 2 < t) :
    (splitG k t).ExactColouring (splitH k t) (k + 1) := by
  refine ⟨split_common_upper hk t, ?_⟩
  intro m hm
  by_cases hb : m ≤ k
  · exact (split_no_common_k hk ht (LabelledGraph.colouring_pad hm hb)).elim
  · omega

#print axioms Journal.Blocks.splitG_root_budget
#print axioms Journal.Blocks.splitH_root_budget
#print axioms Journal.Blocks.split_no_common_k
#print axioms Journal.Blocks.split_exact_common

end Journal.Blocks
