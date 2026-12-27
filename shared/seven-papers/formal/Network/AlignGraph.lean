import Network.AlignSequence
import Network.FanoRates
noncomputable section
namespace Network.Align
open MeasureTheory Filter
open scoped _root_.Topology NNReal Classical
variable {V : Type} [Fintype V] {S : SideGraph V} {d b : ℕ}

/-- Sup norms on the two actual ports. -/
def SupGain (c : GraphIndexCode S d b ℝ) (K : ℝ≥0) :=
  LipschitzWith K c.send ∧ ∀ i, LipschitzWith K (c.receive i)

def flatten (c : GraphIndexCode S d b ℝ) : Code S (@Prod.fst V (Fin d)) (Fin b) where
  send x := c.send fun i j => x (i,j)
  read y x k := c.receive k.1 (y,fun i j => x (i.val,j)) k.2

theorem flat_gain (c : GraphIndexCode S d b ℝ) {K : ℝ≥0} (h : SupGain c K) :
    Gain (flatten c) K := by
  constructor
  · intro x x' r hr hx i
    let g := fun (x : Vec (V × Fin d)) i j => x (i,j)
    have hd : dist (g x) (g x') ≤ r := (dist_pi_le_iff hr).mpr fun v =>
      (dist_pi_le_iff hr).mpr fun j => by simpa [Real.dist_eq,g] using hx (v,j)
    rw [← Real.dist_eq]
    exact (dist_le_pi_dist (c.send (g x)) (c.send (g x')) i).trans
      ((h.1.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left hd K.coe_nonneg))
  · intro y y' x x' i r hr hy hx
    let g := fun (y : Vec (Fin b)) (x : Vec (V × Fin d)) =>
      (y, fun (v : S i.1) (j : Fin d) => x (v.val,j))
    have hd : dist (g y x) (g y' x') ≤ r := by
      change max (dist y y') (dist (g y x).2 (g y' x').2) ≤ r
      exact max_le ((dist_pi_le_iff hr).mpr fun j => by simpa [Real.dist_eq] using hy j)
        ((dist_pi_le_iff hr).mpr fun v => (dist_pi_le_iff hr).mpr fun j => by
          simpa [Real.dist_eq,g] using hx (v.val,j) v.property)
    rw [← Real.dist_eq]
    exact (dist_le_pi_dist (c.receive i.1 (g y x)) (c.receive i.1 (g y' x')) i.2).trans
      (((h.2 i.1).dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left hd K.coe_nonneg))
  · exact h.1.continuous.comp (by fun_prop)
  · apply continuous_pi
    intro i
    exact (continuous_apply i.2).comp ((h.2 i.1).continuous.comp (by fun_prop))

def UniformLimits (S : SideGraph V) : Set ℝ :=
  {β | ∃ (d b : ℕ → ℕ) (c : ∀ n, GraphIndexCode S (d n) (b n) ℝ) (K : ℝ≥0),
    (∀ n, 0 < d n) ∧ Tendsto d atTop atTop ∧ (∀ n, SupGain (c n) K) ∧
    Tendsto (fun n => mse (flatten (c n))) atTop (𝓝 0) ∧
    Tendsto (fun n => (b n:ℝ)/d n) atTop (𝓝 β)}

theorem equal_sequence [Nonempty V] {β : ℝ} (h : β ∈ UniformLimits S) :
    Nonempty (Sequence S (fun _ => 1) β) := by
  obtain ⟨d,b,c,K,hd,hg,hk,he,hr⟩ := h
  refine ⟨{
    X := ⟨fun n => V × Fin (d n),fun _ => inferInstance⟩
    Y := ⟨fun n => Fin (b n),fun _ => inferInstance⟩
    g := fun _ => Prod.fst
    c := fun n => flatten (c n)
    K := K
    s := fun n => d n
    nonneg := K.coe_nonneg
    gain := fun n => flat_gain _ (hk n)
    pos := fun n => by exact_mod_cast hd n
    inputs := ?_
    grow := tendsto_natCast_atTop_atTop.comp hg
    source := ?_
    wire := ?_
    robust := he }⟩
  · intro n
    change 0 < size (V × Fin (d n))
    simp only [size,Fintype.card_prod,Fintype.card_fin]
    exact_mod_cast Nat.mul_pos Fintype.card_pos (hd n)
  · intro v
    apply tendsto_const_nhds.congr
    intro n
    let e : {x : V × Fin (d n) // x.1 = v} ≃ Fin (d n) :=
      { toFun x := x.val.2
        invFun j := ⟨(v,j),rfl⟩
        left_inv x := Subtype.ext (Prod.ext x.property.symm rfl)
        right_inv _ := rfl }
    change (1:ℝ) = population (fun x : V × Fin (d n) => x.1 = v) / d n
    unfold population size
    rw [Fintype.card_congr e,Fintype.card_fin,div_self (by exact_mod_cast (hd n).ne')]
  · change Tendsto (fun n => size (Fin (b n)) / d n) atTop (𝓝 β)
    simpa [size] using hr

#print axioms equal_sequence
end Network.Align