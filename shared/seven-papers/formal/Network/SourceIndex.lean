import Network.SourceAlphabetRates
import Network.FanoRates

namespace Network.Source
open Set Finset Filter
open scoped _root_.Topology

variable {s : ℕ} (S : SideInfo s)

/-- The single broadcast is gate 0. Gate i+1 has only that wire and the
    authorized raw groups S i, with demand i. -/
def indexDAG : Topology s (s+1) where
  raw := Fin.cases univ S
  incoming := Fin.cases ∅ (fun _ => {0})
  demand := Fin.cases none some
  earlier := by
    intro v w h
    cases v using Fin.cases with
    | zero => simp at h
    | succ i => simp at h; subst w; exact Fin.succ_pos _
  incomingWire := by
    intro v w h
    cases v using Fin.cases with
    | zero => simp at h
    | succ i => simp at h; subst w; rfl

def castWire : Wire (indexDAG S) := ⟨0,rfl⟩

theorem castWire_unique (w : Wire (indexDAG S)) : w.val = 0 := by
  obtain ⟨v,hv⟩ := w
  cases v using Fin.cases with
  | zero => rfl
  | succ i => simp [indexDAG] at hv

def ray (a c : ℝ) : Rate (indexDAG S) := (fun _ => a, fun _ => c)

def symmetricCosts (R : Set (Rate (indexDAG S))) : Set ℝ := {c | ray S 1 c ∈ R}

theorem index_binary_diagram {d b : ℕ} (g : IndexBinary S d b) (hg : IndexExact Set.univ g) :
    ∃ f : Discrete (indexDAG S) (fun _ => d) (fun _ => b) 2 2, ZeroError (indexDAG S) f := by
  let G := indexDAG S
  let A := fun _ : Fin s => d
  let B := fun _ : Fin (s+1) => b
  let V := DiscreteValue G A B 2 2
  let port (v : Fin (s+1)) := Inputs G (fun i => Digits 2 (A i)) V v
  let we := wireLabels G (d := A) (b := B) (p := 2) (q := 2) (v := 0) rfl
  let recv (i : Fin s) := demandLabels G (d := A) (b := B) (p := 2) (q := 2)
    (v := i.succ) (i := i) (by simp [G,indexDAG])
  let z (i : Fin s) : ↥(G.incoming i.succ) := ⟨0,by simp [G,indexDAG]⟩
  let j' (i : Fin s) (j : S i) : ↥(G.raw i.succ) := ⟨j.val,by simpa [G,indexDAG] using j.property⟩
  let f : Discrete G A B 2 2 := Fin.cases (motive := fun v => port v → V v)
    (fun x => we.symm (g.send fun i => x.1 ⟨i,by simp [G,indexDAG]⟩))
    (fun i x => (recv i).symm (g.decode i (we (x.2 (z i)),fun j => x.1 (j' i j))))
  refine ⟨f,fun x v i hv => ?_⟩
  cases v using Fin.cases with
  | zero => simp [indexDAG] at hv
  | succ k =>
    have he : k = i := by simpa [indexDAG] using hv
    subst i
    have h0 : run G f x 0 = we.symm (g.send x) := by rw [run_ports]; rfl
    rw [run_ports]
    apply (recv k).injective
    change recv k ((recv k).symm (g.decode k (we (run G f x 0),fun j => x j))) = _
    rw [h0,we.apply_symm_apply,Equiv.apply_symm_apply,hg x (fun _ _ => trivial)]
    exact (demandLabels_wanted G hv x).symm

theorem index_binary_ray {d b : ℕ} (g : IndexBinary S d b) (hg : IndexExact Set.univ g)
    {N : ℝ} (hN : 0 < N) : ray S (d/N) (b/N) ∈ DiscreteRegion (indexDAG S) := by
  obtain ⟨f,hf⟩ := index_binary_diagram S g hg
  exact subset_closure ⟨_,_,N,hN,f,hf,rfl⟩

variable {S} {d : Fin s → ℕ} {b : Fin (s+1) → ℕ}

theorem successful_decode (f : Discrete (indexDAG S) d b 2 2) (i : Fin s)
    {x y : BinarySources d} (hx : BinarySuccess (indexDAG S) f x)
    (hy : BinarySuccess (indexDAG S) f y)
    (hw : run (indexDAG S) f x 0 = run (indexDAG S) f y 0)
    (he : ∀ j ∈ S i, x j = y j) : x i = y i := by
  let G := indexDAG S
  let v : DemandGate G := ⟨i.succ,by simp [G,indexDAG]⟩
  have hi : G.demand v = some i := by simp [G,v,indexDAG]
  have hports : ports G v x (run G f x) = ports G v y (run G f y) := by
    apply Prod.ext
    · funext w
      exact he _ (by simpa [G,v,indexDAG] using w.property)
    · funext w
      have hw' : w.val = 0 := by simpa [G,v,indexDAG] using w.property
      change run G f x w.val = run G f y w.val
      rw [hw']
      exact hw
  have h : run G f x v = run G f y v := by rw [run_ports,run_ports G f y,hports]
  rw [hx v,hy v,discreteWanted_unique G _ hi x,discreteWanted_unique G _ hi y] at h
  have hh := congrArg (demandLabels G hi) h
  rwa [demandLabels_wanted,demandLabels_wanted] at hh

#print axioms Network.Source.index_binary_ray
#print axioms Network.Source.successful_decode
end Network.Source
