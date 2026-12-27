import Network.Assouad
import Mathlib.Logic.Equiv.Fin.Basic

namespace Network

open Set Filter
open scoped _root_.Topology

variable {s n : ℕ} (G : Topology s n)

abbrev Wire := {v : Fin n // G.demand v = none}
abbrev Rate := (Fin s → ℝ) × (Wire G → ℝ)

noncomputable def normalized (d : Fin s → ℕ) (b : Fin n → ℕ) (N : ℝ) : Rate G :=
  (fun i => ↑(d i) / N, fun w => ↑(b w) / N)

def ExactLimits (K : Set ℝ) : Set (Rate G) :=
  {u | ∃ (d : ℕ → Fin s → ℕ) (b : ℕ → Fin n → ℕ) (N : ℕ → ℝ) (L : Fin n → NNReal),
    (∀ j, 0 < N j) ∧ Tendsto N atTop atTop ∧
    (∀ j, ∃ f : Analog G (d j) (b j), Exact G K f ∧ Gains G L f) ∧
    Tendsto (fun j => normalized G (d j) (b j) (N j)) atTop (𝓝 u)}

def ExactRegion (K : Set ℝ) : Set (Rate G) := closure (ExactLimits G K)

def LinearRates : Set (Rate G) :=
  {u | ∃ (d : Fin s → ℕ) (b : Fin n → ℕ) (N : ℝ) (_ : 0 < N) (g : Linear G d b),
    Exact G univ (fun v => g v) ∧ u = normalized G d b N}

def LinearRegion : Set (Rate G) := closure (LinearRates G)

variable {d : Fin s → ℕ} {b : Fin n → ℕ}

theorem outputDim_parallel (k : ℕ) (v : Fin n) :
    outputDim G (fun i => k * d i) (fun w => k * b w) v = k * outputDim G d b v := by
  cases hv : G.demand v <;> simp [outputDim, hv]

def replicatedCoord (k : ℕ) (v : Fin n) :
    Fin k × Fin (outputDim G d b v) ≃
      Fin (outputDim G (fun i => k * d i) (fun w => k * b w) v) :=
  finProdFinEquiv.trans (finCongr (outputDim_parallel G k v).symm)

noncomputable def parallel (f : Analog G d b) (k : ℕ) :
    Analog G (fun i => k * d i) (fun v => k * b v) := fun v p j =>
  let i := ((replicatedCoord G k v).symm j).1
  let l := ((replicatedCoord G k v).symm j).2
  f v (fun a t => p.1 a (finProdFinEquiv (i,t)),
    fun w t => p.2 w (replicatedCoord G k w (i,t))) l

noncomputable def sourceCopy {k : ℕ} (x : Source (fun i => k * d i)) (i : Fin k) : Source d :=
  fun a l => x a (finProdFinEquiv (i,l))

theorem run_parallel (f : Analog G d b) (k : ℕ) (x : Source (fun i => k * d i))
    (i : Fin k) (v : Fin n) (l : Fin (outputDim G d b v)) :
    run G (parallel G f k) x v (replicatedCoord G k v (i,l)) = run G f (sourceCopy x i) v l := by
  induction v using (measure (fun v : Fin n => v.val)).wf.induction with
  | h v ih =>
    rw [run_ports G (parallel G f k) x v, run_ports G f (sourceCopy x i) v]
    simp only [parallel, Equiv.symm_apply_apply]
    have hports :
        ((fun a : G.raw v => sourceCopy x i a), fun w : G.incoming v => fun t =>
          run G (parallel G f k) x w (replicatedCoord G k w (i,t))) =
        ports G v (sourceCopy x i) (run G f (sourceCopy x i)) := by
      apply Prod.ext
      · rfl
      · funext w t
        exact ih w (G.earlier v w w.property) t
    exact congrArg (fun p => f v p l) hports

theorem parallel_exact {K : Set ℝ} (f : Analog G d b) (hf : Exact G K f) (k : ℕ) :
    Exact G K (parallel G f k) := by
  intro x hx v i hv
  funext j
  obtain ⟨⟨a,l⟩, rfl⟩ := (replicatedCoord G k v).surjective j
  rw [run_parallel]
  rw [hf (sourceCopy x a) (fun u t => hx u (finProdFinEquiv (a,t))) v i hv]
  unfold wanted sourceCopy
  congr 1
  apply Fin.ext
  simp only [replicatedCoord, Equiv.trans_apply, finCongr_apply, Fin.val_cast]
  change l.val + d i * a.val = l.val + outputDim G d b v * a.val
  simp [outputDim, hv]

theorem parallel_gains (f : Analog G d b) {L : Fin n → NNReal} (hf : Gains G L f)
    (k : ℕ) : Gains G L (parallel G f k) := by
  intro v
  apply LipschitzWith.of_dist_le_mul
  intro x y
  apply (dist_pi_le_iff (mul_nonneg (L v).coe_nonneg dist_nonneg)).2
  intro j
  obtain ⟨⟨i,l⟩, rfl⟩ := (replicatedCoord G k v).surjective j
  simp only [parallel, Equiv.symm_apply_apply]
  let slice (z : Inputs G (fun a => Block (k * d a))
      (fun w => Block (outputDim G (fun a => k * d a) (fun w => k * b w) w)) v) :
      Inputs G (fun a => Block (d a)) (fun w => Block (outputDim G d b w)) v :=
    (fun a t => z.1 a (finProdFinEquiv (i,t)), fun w t => z.2 w (replicatedCoord G k w (i,t)))
  change dist (f v (slice x) l) (f v (slice y) l) ≤ _
  have hd : dist (slice x) (slice y) ≤ dist x y := by
    rw [Prod.dist_eq, max_le_iff]
    constructor
    · apply (dist_pi_le_iff dist_nonneg).2
      intro a
      apply (dist_pi_le_iff dist_nonneg).2
      intro t
      exact (dist_le_pi_dist (x.1 a) (y.1 a) _).trans
        ((dist_le_pi_dist x.1 y.1 a).trans (by rw [Prod.dist_eq]; exact le_max_left _ _))
    · apply (dist_pi_le_iff dist_nonneg).2
      intro w
      apply (dist_pi_le_iff dist_nonneg).2
      intro t
      exact (dist_le_pi_dist (x.2 w) (y.2 w) _).trans
        ((dist_le_pi_dist x.2 y.2 w).trans (by rw [Prod.dist_eq]; exact le_max_right _ _))
  exact (dist_le_pi_dist _ _ l).trans (((hf v).dist_le_mul _ _).trans
    (mul_le_mul_of_nonneg_left hd (L v).coe_nonneg))

theorem finite_exact_mem_limits {K : Set ℝ} (f : Analog G d b) (hf : Exact G K f)
    {L : Fin n → NNReal} (hL : Gains G L f) {N : ℝ} (hN : 0 < N) :
    normalized G d b N ∈ ExactLimits G K := by
  let k (j : ℕ) := j+1
  have hk (j : ℕ) : (0 : ℝ) < k j := by dsimp [k]; positivity
  refine ⟨fun j i => k j * d i, fun j v => k j * b v, fun j => k j * N, L,
    fun j => mul_pos (hk j) hN, ?_, fun j => ⟨parallel G f (k j),
      parallel_exact G f hf _, parallel_gains G f hL _⟩, ?_⟩
  · have hcast : Tendsto (fun j : ℕ => (k j : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
    exact hcast.atTop_mul_const hN
  · have he (j : ℕ) : normalized G (fun i => k j * d i) (fun i => k j * b i) (k j * N) =
        normalized G d b N := by
      apply Prod.ext <;> funext i <;> simp only [normalized, Nat.cast_mul] <;>
        exact mul_div_mul_left _ _ (hk j).ne'
    simp only [he, tendsto_const_nhds]

/-- Closed, block-asymptotic equality on compact sources of Assouad dimension one.
    The only external input is the scalar case of the Fraser–Yu weak tangent theorem. -/
theorem assouad_one_region
    (fraserYu : ∀ K : Set ℝ, K.Nonempty → IsCompact K → assouadDim K = 1 →
      IntervalWeakApproximation K)
    {K : Set ℝ} (hne : K.Nonempty) (hcompact : IsCompact K) (hdim : assouadDim K = 1) :
    ExactRegion G K = LinearRegion G := by
  apply le_antisymm
  · apply closure_minimal _ isClosed_closure
    rintro u ⟨d, b, N, L, hN, _, hf, hu⟩
    apply mem_closure_of_tendsto hu
    apply Eventually.of_forall
    intro j
    obtain ⟨g, hg, _⟩ := (assouad_one_finite G fraserYu hne hcompact hdim L).mp (hf j)
    exact ⟨d j, b j, N j, hN j, g, hg, rfl⟩
  · apply closure_mono
    rintro u ⟨d, b, N, hN, g, hg, rfl⟩
    obtain ⟨hf, hL⟩ := linear_restrict G g hg K
    exact finite_exact_mem_limits G (fun v => g v) hf hL hN

#print axioms Network.parallel_exact
#print axioms Network.assouad_one_region

end Network
