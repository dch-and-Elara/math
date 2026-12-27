import Network.Linearization
import Mathlib.Topology.Ultrafilter
import Mathlib.Analysis.SpecificLimits.Basic

namespace Network

open Filter Set
open scoped _root_.Topology

variable {s n : ℕ} (G : Topology s n) {d : Fin s → ℕ} {b : Fin n → ℕ}

/-- Arbitrarily fine normalized approximations of the unit interval, centered at a
    point of the source support. Only this consequence of an interval tangent is used. -/
def FineIntervalPatches (K : Set ℝ) : Prop :=
  ∀ ε > (0 : ℝ), ∃ a ∈ K, ∃ r > (0 : ℝ),
    ∀ y ∈ Icc (-1 : ℝ) 1, ∃ z ∈ K, dist (a + r * y) z ≤ r * ε

theorem wanted_lipschitz {v : Fin n} {i : Fin s} (h : G.demand v = some i) :
    LipschitzWith 1 (wanted G (d := d) (b := b) h) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [NNReal.coe_one, one_mul]
  apply (dist_pi_le_iff dist_nonneg).2
  intro k
  exact (dist_le_pi_dist (x i) (y i) _).trans (dist_le_pi_dist x y i)

noncomputable def rescale (f : Analog G d b) (a : Source d) (r : ℝ) : Analog G d b :=
  fun v p => r⁻¹ • (f v (ports G v a (run G f a) + r • p) - run G f a v)

theorem rescale_zero (f : Analog G d b) (a : Source d) (r : ℝ) (v : Fin n) :
    rescale G f a r v 0 = 0 := by
  simp [rescale, ← run_ports G f a v]

theorem rescale_gains (f : Analog G d b) (a : Source d) {r : ℝ} (hr : 0 < r)
    {L : Fin n → NNReal} (hL : Gains G L f) : Gains G L (rescale G f a r) := by
  intro v
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [rescale, dist_smul₀, Real.norm_eq_abs, abs_inv, abs_of_pos hr, dist_sub_right]
  have h := (hL v).dist_le_mul (ports G v a (run G f a) + r • x)
    (ports G v a (run G f a) + r • y)
  rw [dist_add_left, dist_smul₀, Real.norm_eq_abs, abs_of_pos hr] at h
  calc
    _ ≤ r⁻¹ * ((L v : ℝ) * (r * dist x y)) :=
      mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hr.le)
    _ = _ := by field_simp

theorem run_rescale (f : Analog G d b) (a : Source d) {r : ℝ} (hr : r ≠ 0)
    (x : Source d) (v : Fin n) :
    run G (rescale G f a r) x v =
      r⁻¹ • (run G f (a + r • x) v - run G f a v) := by
  apply run_unique
  intro w
  unfold rescale
  congr 2
  rw [run_ports G f (a + r • x) w]
  congr 1
  apply Prod.ext
  · rfl
  · funext j
    change run G f (a + r • x) j =
      run G f a j + r • (r⁻¹ • (run G f (a + r • x) j - run G f a j))
    rw [smul_smul, mul_inv_cancel₀ hr, one_smul, add_sub_cancel]

/-- Compactness of centered ambient local maps in the topology of pointwise convergence. -/
theorem diagram_cluster {L : Fin n → NNReal} (f : ℕ → Analog G d b)
    (hL : ∀ j, Gains G L (f j)) (h0 : ∀ j v, f j v 0 = 0) :
    ∃ (g : Analog G d b) (U : Ultrafilter ℕ), (U : Filter ℕ) ≤ atTop ∧
      Gains G L g ∧ ∀ v p, Tendsto (fun j => f j v p) (U : Filter ℕ) (𝓝 (g v p)) := by
  let S : Set (Analog G d b) := Set.univ.pi fun v =>
    Set.univ.pi fun p => Metric.closedBall (0 : Block (outputDim G d b v)) ((L v : ℝ) * ‖p‖)
  have hS : IsCompact S := isCompact_univ_pi fun _ => isCompact_univ_pi fun _ =>
    isCompact_closedBall _ _
  have hmem (j : ℕ) : f j ∈ S := by
    intro v _ p _
    simpa [h0 j v] using (hL j v).dist_le_mul p 0
  have hmap : Filter.map f atTop ≤ 𝓟 S :=
    le_principal_iff.mpr (Filter.mem_map.mpr (Eventually.of_forall hmem))
  obtain ⟨g, _, hg⟩ := hS.exists_mapClusterPt hmap
  obtain ⟨U, hU, hlim⟩ := mapClusterPt_iff_ultrafilter.mp hg
  have hpoint (v : Fin n) (p : Inputs G (fun i => Block (d i))
      (fun w => Block (outputDim G d b w)) v) :
      Tendsto (fun j => f j v p) (U : Filter ℕ) (𝓝 (g v p)) :=
    tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hlim v) p
  refine ⟨g, U, hU, fun v => LipschitzWith.of_dist_le_mul fun x y => ?_, hpoint⟩
  exact le_of_tendsto_of_tendsto' ((hpoint v x).dist (hpoint v y))
    tendsto_const_nhds (fun j => (hL j v).dist_le_mul x y)

theorem run_tendsto (f : ℕ → Analog G d b) (g : Analog G d b)
    {U : Filter ℕ} {L : Fin n → NNReal} (hL : ∀ j, Gains G L (f j))
    (hpoint : ∀ v p, Tendsto (fun j => f j v p) U (𝓝 (g v p)))
    (x : Source d) (v : Fin n) :
    Tendsto (fun j => run G (f j) x v) U (𝓝 (run G g x v)) := by
  induction v using (measure (fun v : Fin n => v.val)).wf.induction with
  | h v ih =>
    let p := ports G v x (run G g x)
    let p' (j : ℕ) := ports G v x (run G (f j) x)
    have hp : Tendsto p' U (𝓝 p) :=
      tendsto_const_nhds.prodMk_nhds (tendsto_pi_nhds.mpr fun w : G.incoming v =>
        ih w (G.earlier v w w.property))
    have ht : Tendsto (fun j => f j v (p' j)) U (𝓝 (g v p)) := by
      apply tendsto_iff_dist_tendsto_zero.mpr
      have hdist : Tendsto (fun j => dist (p' j) p) U (𝓝 0) :=
        tendsto_iff_dist_tendsto_zero.mp hp
      have hdist₂ : Tendsto (fun j => dist (f j v p) (g v p)) U (𝓝 0) :=
        tendsto_iff_dist_tendsto_zero.mp (hpoint v p)
      have hbound (j : ℕ) : dist (f j v (p' j)) (g v p) ≤
          (L v : ℝ) * dist (p' j) p + dist (f j v p) (g v p) :=
        (dist_triangle (f j v (p' j)) (f j v p) (g v p)).trans
          (add_le_add_left ((hL j v).dist_le_mul (p' j) p) (dist (f j v p) (g v p)))
      exact squeeze_zero (fun _ => dist_nonneg) hbound
        (by simpa using (hdist.const_mul (L v : ℝ)).add hdist₂)
    simpa only [p', p, ← run_ports] using ht

/-- Interval patches transfer exact analog computation to an open source cube. -/
theorem interval_patch_linearize {K : Set ℝ} (hK : FineIntervalPatches K)
    (f : Analog G d b) (hf : Exact G K f) {L : Fin n → NNReal} (hL : Gains G L f) :
    ∃ g : Linear G d b, Exact G univ (fun v => g v) ∧ ∀ v, ‖g v‖ ≤ (L v : ℝ) := by
  let ε (j : ℕ) : ℝ := 1 / (↑j + 1)
  have hε (j : ℕ) : 0 < ε j := by dsimp [ε]; positivity
  choose a ha r hr hpatch using fun j => hK (ε j) (hε j)
  let base (j : ℕ) : Source d := fun _ _ => a j
  let F (j : ℕ) := rescale G f (base j) (r j)
  have hF (j : ℕ) : Gains G L (F j) := rescale_gains G f _ (hr j) hL
  obtain ⟨g, U, hU, hg, huv⟩ := diagram_cluster G F hF fun j => rescale_zero G f _ _
  apply linearize_open G g hg (U := Metric.ball (0 : Source d) 1)
    Metric.isOpen_ball (Metric.nonempty_ball.mpr zero_lt_one)
  intro x hx v i hv
  obtain ⟨C, hC⟩ := realized_lipschitz G f hL v
  have hx' (k : Fin s) (l : Fin (d k)) : x k l ∈ Icc (-1 : ℝ) 1 := by
    have h := (norm_le_pi_norm (x k) l).trans (norm_le_pi_norm x k)
    rw [Real.norm_eq_abs] at h
    have hxnorm : ‖x‖ < 1 := by simpa [Metric.mem_ball] using hx
    exact abs_le.mp (h.trans hxnorm.le)
  have he (j : ℕ) : dist (run G (F j) x v) (wanted G hv x) ≤ ((C : ℝ) + 1) * ε j := by
    choose z hz hdist using fun k l => hpatch j (x k l) (hx' k l)
    have hj := mul_nonneg (hr j).le (hε j).le
    have hd : dist (base j + r j • x) z ≤ r j * ε j :=
      (dist_pi_le_iff hj).2 fun k => (dist_pi_le_iff hj).2 (hdist k)
    have hbase : run G f (base j) v = wanted G hv (base j) := hf _ (fun _ _ => ha j) v i hv
    have htarget :
        wanted G (b := b) hv (base j + r j • x) - wanted G hv (base j) =
        r j • wanted G hv x := by
      change wantedLinear G hv (base j + r j • x) - wantedLinear G hv (base j) =
        r j • wantedLinear G hv x
      rw [map_add, map_smul, add_sub_cancel_left]
    have hdist' : dist (run G f (base j + r j • x) v) (wanted G hv (base j + r j • x)) ≤
        ((C : ℝ) + 1) * (r j * ε j) := calc
      _ ≤ dist (run G f (base j + r j • x) v) (run G f z v) +
          dist (wanted G hv z) (wanted G hv (base j + r j • x)) := by
        simpa only [hf z hz v i hv] using dist_triangle
          (run G f (base j + r j • x) v) (run G f z v) (wanted G hv (base j + r j • x))
      _ ≤ _ := by
        rw [add_mul, one_mul]
        exact add_le_add ((hC.dist_le_mul _ _).trans
          (mul_le_mul_of_nonneg_left hd C.coe_nonneg))
          (by rw [dist_comm]; simpa using
            ((wanted_lipschitz G hv).dist_le_mul (base j + r j • x) z).trans (by simpa using hd))
    rw [run_rescale G f _ (hr j).ne', hbase, ← one_smul ℝ (wanted G hv x)]
    rw [show (1 : ℝ) = (r j)⁻¹ * r j from (inv_mul_cancel₀ (hr j).ne').symm,
      ← smul_smul, ← htarget, dist_smul₀, dist_sub_right, Real.norm_eq_abs, abs_inv,
      abs_of_pos (hr j)]
    exact (mul_le_mul_of_nonneg_left hdist' (inv_nonneg.mpr (hr j).le)).trans_eq (by
      rw [show (r j)⁻¹ * ((↑C + 1) * (r j * ε j)) =
        ((r j)⁻¹ * r j) * ((↑C + 1) * ε j) by ring, inv_mul_cancel₀ (hr j).ne', one_mul])
  have hlim := (run_tendsto G F g hF huv x v).dist
    (tendsto_const_nhds (x := wanted G hv x) (f := (U : Filter ℕ)))
  have hlimε : Tendsto ε (U : Filter ℕ) (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.mono_left hU
  have hzero : dist (run G g x v) (wanted G hv x) ≤ 0 :=
    le_of_tendsto_of_tendsto' hlim (by simpa using hlimε.const_mul ((C : ℝ) + 1)) he
  exact dist_le_zero.mp hzero

#print axioms Network.interval_patch_linearize

end Network
