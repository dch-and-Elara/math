import Forests.Graph
import Mathlib.Data.Fin.Basic

namespace Journal.Forests

open LabelledGraph

namespace ReachCheck

variable {n m : Nat}

/-- One relaxation of the reached vertex set along a selected labelled edge. -/
def relax (K : LabelledGraph (Fin n) (Fin m)) (s : Fin m → Bool)
    (seen : List (Fin n)) (e : Fin m) : List (Fin n) :=
  let u := (K.ends e).1
  let v := (K.ends e).2
  if s e then
    if u ∈ seen then
      if v ∈ seen then seen else v :: seen
    else if v ∈ seen then u :: seen else seen
  else seen

def flood (K : LabelledGraph (Fin n) (Fin m)) (s : Fin m → Bool)
    (start : Fin n) : Nat → List (Fin n)
  | 0 => [start]
  | i + 1 => (List.finRange m).foldl (relax K s) (flood K s start i)

private theorem relax_reaches (K : LabelledGraph (Fin n) (Fin m)) (s : Fin m → Bool)
    {start : Fin n} {seen : List (Fin n)} (e : Fin m)
    (h : ∀ v ∈ seen, Reach (K.Adj (fun f => s f = true)) start v) :
    ∀ v ∈ relax K s seen e, Reach (K.Adj (fun f => s f = true)) start v := by
  dsimp only [relax]
  split
  · rename_i he
    have hadj : K.Adj (fun f => s f = true) (K.ends e).1 (K.ends e).2 :=
      ⟨e, he, Or.inl ⟨rfl, rfl⟩⟩
    split
    · rename_i hu
      split
      · exact h
      · intro v hv
        rcases List.mem_cons.mp hv with rfl | hv
        · exact (h _ hu).tail hadj
        · exact h _ hv
    · split
      · rename_i hv
        intro v hv'
        rcases List.mem_cons.mp hv' with rfl | hv'
        · exact (h _ hv).tail (adj_symm hadj)
        · exact h _ hv'
      · exact h
  · exact h

theorem reaches (K : LabelledGraph (Fin n) (Fin m)) (s : Fin m → Bool)
    (start : Fin n) (fuel : Nat) :
    ∀ v ∈ flood K s start fuel, Reach (K.Adj (fun f => s f = true)) start v := by
  have hfold (xs : List (Fin m)) (seen : List (Fin n))
      (hs : ∀ v ∈ seen, Reach (K.Adj (fun f => s f = true)) start v) :
      ∀ v ∈ xs.foldl (relax K s) seen, Reach (K.Adj (fun f => s f = true)) start v := by
    induction xs generalizing seen with
    | nil => exact hs
    | cons e xs ih => exact ih _ (relax_reaches K s e hs)
  induction fuel with
  | zero => simpa only [flood, List.mem_singleton, forall_eq] using
      (Reach.refl : Reach (K.Adj (fun f => s f = true)) start start)
  | succ _ ih => exact hfold _ _ ih

/-- A cut for each selected edge, computed by flooding with that edge removed.
The checker tests the cut directly, so its soundness does not need a fuel bound. -/
def cut (K : LabelledGraph (Fin n) (Fin m)) (s : Fin m → Bool) (e : Fin m) :=
  flood K (fun f => s f && decide (f ≠ e)) (K.ends e).1 n

def forestTest (K : LabelledGraph (Fin n) (Fin m)) (s : Fin m → Bool) : Prop :=
  ∀ e, s e = true →
    (K.ends e).1 ∈ cut K s e ∧ (K.ends e).2 ∉ cut K s e ∧
    ∀ f, s f = true → f ≠ e → ((K.ends f).1 ∈ cut K s e ↔ (K.ends f).2 ∈ cut K s e)

instance (K : LabelledGraph (Fin n) (Fin m)) (s : Fin m → Bool) :
    Decidable (forestTest K s) := by
  letI (e : Fin m) : Decidable (∀ f, s f = true → f ≠ e →
      ((K.ends f).1 ∈ cut K s e ↔ (K.ends f).2 ∈ cut K s e)) :=
    Nat.decidableForallFin _
  unfold forestTest
  exact Nat.decidableForallFin _

theorem forest_of_test (K : LabelledGraph (Fin n) (Fin m)) (s : Fin m → Bool)
    (h : forestTest K s) : K.Forest (fun e => s e = true) := by
  exact forest_iff_cuts.mpr fun e he => ⟨(· ∈ cut K s e), h e he⟩

def deleteSelect (K : LabelledGraph (Fin n) (Fin m)) (z : Option (Fin n))
    (e : Fin m) : Bool :=
  decide (some (K.ends e).1 ≠ z ∧ some (K.ends e).2 ≠ z)

theorem connected_of_test (K : LabelledGraph (Fin n) (Fin m)) (z : Option (Fin n))
    (hub : Fin n) (h : ∀ v, some v ≠ z → v ∈ flood K (deleteSelect K z) hub n) :
    K.ConnectedOn (fun v => some v ≠ z) := by
  apply connectedOn_of_hub hub
  intro v hv
  apply Reach.reverse (fun h => on_symm h)
  exact (reaches K _ _ _ v (h v hv)).map id (by
    rintro u w ⟨e, he, heq | heq⟩
    · obtain ⟨rfl, rfl⟩ := heq
      exact ⟨⟨e, trivial, Or.inl ⟨rfl, rfl⟩⟩, of_decide_eq_true he⟩
    · obtain ⟨rfl, rfl⟩ := heq
      exact ⟨⟨e, trivial, Or.inr ⟨rfl, rfl⟩⟩, (of_decide_eq_true he).symm⟩)

end ReachCheck
end Journal.Forests
