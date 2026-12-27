import Network.Subcritical

namespace Network.VectorSource
open Set Filter
open scoped _root_.Topology
variable {m s n : ℕ} (G : Topology s n) {d : Fin s → ℕ} {b : Fin n → ℕ}

/-- Per-vector native sup norm, flattened by an isometric reindexing.
    The graph's wires keep their scalar widths. -/
def wide (m : ℕ) (d : Fin s → ℕ) (i : Fin s) := d i * m

def symbol {k : ℕ} (x : Block (k*m)) (j : Fin k) : Block m :=
  fun a => x (finProdFinEquiv (j,a))

def Supported (K : Set (Block m)) (x : Source (wide m d)) : Prop :=
  ∀ i j, symbol (k := d i) (m := m) (x i) j ∈ K

def Exact (K : Set (Block m)) (f : Analog G (wide m d) b) : Prop :=
  ∀ x, Supported (d := d) K x → ∀ v i (h : G.demand v = some i),
    run G f x v = wanted G h x

def ExactLimits (K : Set (Block m)) : Set (Rate G) :=
  {u | ∃ (d : ℕ → Fin s → ℕ) (b : ℕ → Fin n → ℕ) (N : ℕ → ℝ) (L : Fin n → NNReal),
    (∀ j, 0 < N j) ∧ Tendsto N atTop atTop ∧
    (∀ j, ∃ f : Analog G (wide m (d j)) (b j), Exact G K f ∧ Gains G L f) ∧
    Tendsto (fun j => normalized G (d j) (b j) (N j)) atTop (𝓝 u)}

def ExactRegion (K : Set (Block m)) : Set (Rate G) := closure (ExactLimits G K)

theorem realize_from_port_bounds {K : Set (Block m)} (Y : Source (wide m d) → Values (wide m d) b G)
    (L : Fin n → NNReal)
    (hY : ∀ x, Supported (d := d) K x → ∀ v i (hv : G.demand v = some i), Y x v = wanted G hv x)
    (hL : ∀ v x y, Supported (d := d) K x → Supported (d := d) K y →
      dist (Y x v) (Y y v) ≤ (L v : ℝ) * dist (ports G v x (Y x)) (ports G v y (Y y))) :
    ∃ f : Analog G (wide m d) b, Exact G K f ∧ Gains G L f := by
  classical
  let X := {x : Source (wide m d) // Supported (d := d) K x}
  let P (v : Fin n) (x : X) := ports G v x.val (Y x.val)
  let g (v : Fin n) (z : Inputs G (fun i => Block (wide m d i))
      (fun w => Block (outputDim G (wide m d) b w)) v) :=
    if h : z ∈ range (P v) then Y (Classical.choose h).val v else 0
  have hg (v : Fin n) (x : X) : g v (P v x) = Y x.val v := by
    let h : P v x ∈ range (P v) := mem_range_self x
    have hc : P v (Classical.choose h) = P v x := Classical.choose_spec h
    unfold g
    rw [dite_eq_left h]
    apply dist_le_zero.mp
    simpa [P, hc] using (hL v (Classical.choose h).val x.val
      (Classical.choose h).property x.property)
  have he (v : Fin n) : LipschitzOnWith (L v) (g v) (range (P v)) := by
    apply LipschitzOnWith.of_dist_le_mul
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    rw [hg, hg]
    exact hL v x.val y.val x.property y.property
  choose f hf heq using fun v => (he v).extend_pi
  have hrun (x : X) (v : Fin n) : run G f x.val v = Y x.val v := by
    apply run_unique
    intro w
    exact (hg w x).symm.trans ((heq w) (mem_range_self x))
  exact ⟨f, fun x hx v i hv => (hrun ⟨x, hx⟩ v).trans (hY x hx v i hv), hf⟩


#print axioms Network.VectorSource.realize_from_port_bounds
end Network.VectorSource
