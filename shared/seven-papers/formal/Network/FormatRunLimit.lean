import Network.FormatDefinability

namespace Network

open Set Filter
open scoped _root_.Topology NNReal

variable {s n : ℕ} (G : Topology s n) {d : Fin s → ℕ} {b : Fin n → ℕ}
  (L : SourceLayout G)

/-- Uniform convergence of downstream maps propagates through the actual
    graph execution. The input boxes must contain the reached parent
    tuples for the approximants as well as the limit. -/
theorem format_graph_run_uniform (f : Analog G d b) (F : ℕ → Analog G d b)
    (Z : Set ((i : Fin s) → FormatGraphSpace (d := d) (b := b) G L i))
    (B : (v : Fin n) → Set (Inputs G (fun i => Block (d i)) (fun v => Block (outputDim G d b v)) v))
    (gain : Fin n → NNReal)
    (hlip : ∀ v, L.origin v = none → LipschitzOnWith (gain v) (f v) (B v))
    (hF : ∀ v, L.origin v = none → ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop,
      ∀ p ∈ B v, dist (F k v p) (f v p) ≤ ε)
    (hbox : ∀ k v z, z ∈ Z →
      ports G v (fun i => (z i).1) (formatGraphRun G L (F k) z) ∈ B v)
    (hbox' : ∀ v z, z ∈ Z → ports G v (fun i => (z i).1) (formatGraphRun G L f z) ∈ B v)
    (v : Fin n) (ε : ℝ) (hε : 0 < ε) : ∀ᶠ k in atTop,
    ∀ z ∈ Z, dist (formatGraphRun G L (F k) z v) (formatGraphRun G L f z v) ≤ ε := by
  by_cases h : L.origin v = none
  · let δ := ε/(2*((gain v:ℝ)+1))
    have hδ : 0 < δ := by dsimp [δ]; positivity
    have hp (w : G.incoming v) := format_graph_run_uniform f F Z B gain hlip hF hbox hbox' w.val δ hδ
    filter_upwards [hF v h (ε/2) (half_pos hε), Filter.eventually_all.mpr hp] with k hk hp
    intro z hz
    let p := ports G v (fun i => (z i).1) (formatGraphRun G L (F k) z)
    let q := ports G v (fun i => (z i).1) (formatGraphRun G L f z)
    have hd : dist p q ≤ δ := by
      rw [Prod.dist_eq]
      apply max_le
      · simpa only [p, q, ports, dist_self] using hδ.le
      · exact (dist_pi_le_iff hδ.le).mpr (fun w => hp w z hz)
    have hmul : (gain v:ℝ)*δ ≤ ε/2 := by
      dsimp [δ]
      rw [← mul_div_assoc]
      apply (div_le_iff₀ (by positivity)).mpr
      nlinarith only [hε]
    have htri := dist_triangle (F k v p) (f v p) (f v q)
    have hr (g : Analog G d b) : formatGraphRun G L g z v =
        g v (ports G v (fun i => (z i).1) (formatGraphRun G L g z)) := by
      rw [formatGraphRun, dite_eq_left h]
      rfl
    rw [hr (F k), hr f]
    change dist (F k v p) (f v q) ≤ ε
    have h₁ := hk p (hbox k v z hz)
    have h₂ := ((hlip v h).dist_le_mul p (hbox k v z hz) q (hbox' v z hz)).trans
      (mul_le_mul_of_nonneg_left hd (gain v).coe_nonneg)
    linarith only [htri,h₁,h₂,hmul]
  · exact Eventually.of_forall fun k z _ => by
      have hr (g : Analog G d b) : formatGraphRun G L g z v =
          (z (Option.ne_none_iff_exists'.mp h).choose).2 ⟨v,(Option.ne_none_iff_exists'.mp h).choose_spec⟩ := by
        rw [formatGraphRun, dite_eq_right h]
      rw [hr (F k), hr f, dist_self]
      exact hε.le
termination_by v.val
decreasing_by exact G.earlier v w w.property

#print axioms Network.format_graph_run_uniform

end Network
