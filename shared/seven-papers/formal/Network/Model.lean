import Mathlib.Analysis.Normed.Operator.NNNorm
import Mathlib.Topology.MetricSpace.Lipschitz

namespace Network

/-- One gate for each outgoing wire, and one terminal gate for each demanded group.
    Gates with the same authorized ports can be co-located at a vertex. -/
structure Topology (s n : ℕ) where
  raw : Fin n → Finset (Fin s)
  incoming : Fin n → Finset (Fin n)
  demand : Fin n → Option (Fin s)
  earlier : ∀ v w, w ∈ incoming v → w < v
  incomingWire : ∀ v w, w ∈ incoming v → demand w = none

variable {s n : ℕ} (G : Topology s n)

abbrev Inputs (A : Fin s → Type) (W : Fin n → Type) (v : Fin n) :=
  ((i : G.raw v) → A i) × ((w : G.incoming v) → W w)

abbrev Diagram (A : Fin s → Type) (W : Fin n → Type) :=
  (v : Fin n) → Inputs G A W v → W v

def ports {A : Fin s → Type} {W : Fin n → Type}
    (v : Fin n) (x : ∀ i, A i) (y : ∀ w, W w) : Inputs G A W v :=
  (fun i => x i, fun w => y w)

/-- Execute the actual local maps, passing only authorized raw inputs and prior wire values. -/
def run {A : Fin s → Type} {W : Fin n → Type}
    (f : Diagram G A W) (x : ∀ i, A i) (v : Fin n) : W v :=
  f v (fun i => x i, fun w => run f x w)
termination_by v.val
decreasing_by exact G.earlier v w w.property

theorem run_ports {A : Fin s → Type} {W : Fin n → Type}
    (f : Diagram G A W) (x : ∀ i, A i) (v : Fin n) :
    run G f x v = f v (ports G v x (run G f x)) := by
  rw [run]
  rfl

theorem run_unique {A : Fin s → Type} {W : Fin n → Type}
    (f : Diagram G A W) (x : ∀ i, A i) (y : ∀ w, W w)
    (hy : ∀ v, y v = f v (ports G v x y)) (v : Fin n) :
    run G f x v = y v := by
  rw [run_ports, hy v]
  congr 1
  apply Prod.ext
  · rfl
  · funext w
    exact run_unique f x y hy w
termination_by v.val
decreasing_by exact G.earlier v w w.property

abbrev Block (d : ℕ) := Fin d → ℝ

def outputDim (d : Fin s → ℕ) (b : Fin n → ℕ) (v : Fin n) : ℕ :=
  (G.demand v).elim (b v) d

abbrev Analog (d : Fin s → ℕ) (b : Fin n → ℕ) :=
  Diagram G (fun i => Block (d i)) (fun v => Block (outputDim G d b v))

def wanted {d : Fin s → ℕ} {b : Fin n → ℕ} {v : Fin n} {i : Fin s}
    (h : G.demand v = some i) (x : (i : Fin s) → Block (d i)) :
    Block (outputDim G d b v) :=
  fun k => x i (Fin.cast (by simp [outputDim, h]) k)

def Supported {d : Fin s → ℕ} (K : Set ℝ) (x : ∀ i, Block (d i)) : Prop :=
  ∀ i k, x i k ∈ K

def Exact {d : Fin s → ℕ} {b : Fin n → ℕ} (K : Set ℝ) (f : Analog G d b) : Prop :=
  ∀ x, Supported K x → ∀ v i (h : G.demand v = some i),
    run G f x v = wanted G h x

def Gains {d : Fin s → ℕ} {b : Fin n → ℕ} (L : Fin n → NNReal)
    (f : Analog G d b) : Prop :=
  ∀ v, LipschitzWith (L v) (f v)

abbrev Linear (d : Fin s → ℕ) (b : Fin n → ℕ) :=
  (v : Fin n) → Inputs G (fun i => Block (d i)) (fun w => Block (outputDim G d b w)) v
    →L[ℝ] Block (outputDim G d b v)

theorem linear_restrict {d : Fin s → ℕ} {b : Fin n → ℕ} (f : Linear G d b)
    (hf : Exact G Set.univ (fun v => f v)) (K : Set ℝ) :
    Exact G K (fun v => f v) ∧ Gains G (fun v => ‖f v‖₊) (fun v => f v) := by
  exact ⟨fun x _ => hf x (fun _ _ => Set.mem_univ _), fun v => (f v).lipschitzWith⟩

#print axioms Network.linear_restrict

end Network
