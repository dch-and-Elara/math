import Network.SourceVectorModel
import Network.SourceVectorCover

namespace Network.VectorSource
open Set Filter
open scoped _root_.Topology

variable {s n m : ℕ} (G : Topology s n) {d : Fin s → ℕ} {b : Fin n → ℕ}

def FinePatches (K : Set (Block m)) : Prop :=
  ∀ ε > (0 : ℝ), ∃ a ∈ K, ∃ r > (0 : ℝ),
    ∀ y : Block m, ‖y‖ ≤ 1 → ∃ z ∈ K, dist (a + r • y) z ≤ r * ε

def flatten {k : ℕ} (f : Fin k → Block m) : Block (k*m) :=
  fun j => f (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2

theorem symbol_flatten {k : ℕ} (f : Fin k → Block m) (i : Fin k) :
    symbol (flatten f) i = f i := by ext; simp [symbol,flatten]

set_option maxHeartbeats 1200000 in
theorem patch_linearize {K : Set (Block m)} (hK : FinePatches K)
    (f : Analog G (wide m d) b) (hf : Exact G K f) {L : Fin n → NNReal} (hL : Gains G L f) :
    ∃ g : Linear G (wide m d) b, Network.Exact G univ (fun v => g v) ∧ ∀ v, ‖g v‖ ≤ (L v : ℝ) := by
  let ε (j : ℕ) : ℝ := 1 / (↑j + 1)
  have hε (j : ℕ) : 0 < ε j := by dsimp [ε]; positivity
  choose a ha r hr hpatch using fun j => hK (ε j) (hε j)
  let base (j : ℕ) : Source (wide m d) := fun _ => flatten (fun _ => a j)
  let F (j : ℕ) := rescale G f (base j) (r j)
  have hF (j : ℕ) : Gains G L (F j) := rescale_gains G f _ (hr j) hL
  obtain ⟨g, U, hU, hg, huv⟩ := diagram_cluster G F hF fun j => rescale_zero G f _ _
  apply linearize_open G g hg (U := Metric.ball (0 : Source (wide m d)) 1)
    Metric.isOpen_ball (Metric.nonempty_ball.mpr zero_lt_one)
  intro x hx v i hv
  obtain ⟨C, hC⟩ := realized_lipschitz G f hL v
  have hx' (k : Fin s) (l : Fin (d k)) : ‖symbol (m := m) (x k) l‖ ≤ 1 := by
    have hxnorm : ‖x‖ < 1 := by simpa [Metric.mem_ball] using hx
    exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun t =>
      (norm_le_pi_norm (x k) (finProdFinEquiv (l,t))).trans ((norm_le_pi_norm x k).trans hxnorm.le)
  have he (j : ℕ) : dist (run G (F j) x v) (wanted G hv x) ≤ ((C : ℝ) + 1) * ε j := by
    choose w hw hdist using fun k l => hpatch j _ (hx' k l)
    let z : Source (wide m d) := fun k => flatten (w k)
    have hz : Supported (d := d) K z := by
      intro k l
      unfold z
      rw [symbol_flatten]
      exact hw k l
    have hj := mul_nonneg (hr j).le (hε j).le
    have hd : dist (base j + r j • x) z ≤ r j * ε j := by
      refine (dist_pi_le_iff hj).mpr fun k => (dist_pi_le_iff hj).mpr fun t => ?_
      obtain ⟨⟨l,p⟩,rfl⟩ := (finProdFinEquiv (m := d k) (n := m)).surjective t
      change dist (flatten (m := m) (k := d k) (fun _ => a j) (finProdFinEquiv (l,p)) +
        r j * x k (finProdFinEquiv (l,p))) (flatten (w k) (finProdFinEquiv (l,p))) ≤ _
      simpa [flatten,symbol] using (dist_le_pi_dist _ _ p).trans (hdist k l)
    have hbase : run G f (base j) v = wanted G hv (base j) := by
      apply hf _ _ v i hv
      intro k l
      unfold base
      rw [symbol_flatten]
      exact ha j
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

#print axioms Network.VectorSource.patch_linearize
end Network.VectorSource
