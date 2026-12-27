import Network.IntervalLimits
import Network.FormatRMS

namespace Network

open Set MeasureTheory Filter
open scoped _root_.Topology ENNReal NNReal

variable {s d b : ℕ}

/-- The central index instance as an actual ordered DAG. Gate zero is the
    broadcast, and each remaining gate has exactly its own raw side ports. -/
def formatIndexTopology (S : SideInfo s) : Topology s (s+1) where
  raw := Fin.cases Finset.univ S
  incoming := Fin.cases ∅ (fun _ => {0})
  demand := Fin.cases none some
  earlier := by
    intro v
    refine Fin.cases ?_ (fun i => ?_) v
    · intro w hw
      exact (Finset.notMem_empty w hw).elim
    · intro w hw
      have he : w = 0 := Finset.mem_singleton.mp hw
      subst w
      exact Fin.succ_pos i
  incomingWire := by
    intro v
    refine Fin.cases ?_ (fun i => ?_) v
    · intro w hw
      exact (Finset.notMem_empty w hw).elim
    · intro w hw
      have he : w = 0 := Finset.mem_singleton.mp hw
      subst w
      rfl

variable (S : SideInfo s)

private theorem formatIndex_demand_zero :
    (formatIndexTopology S).demand 0 = none := rfl

private theorem formatIndex_output_zero :
    outputDim (formatIndexTopology S) (fun _ => d) (fun _ => b) 0 = b := rfl

private theorem formatIndex_output_succ (i : Fin s) :
    outputDim (formatIndexTopology S) (fun _ => d) (fun _ => b) i.succ = d := rfl

/-- The input tuple at a terminal gate uses the exact broadcast vector
    and original authorized side blocks. -/
def formatIndexTerminal (i : Fin s)
    (x : Block b × ((j : S i) → Block d)) :
    Inputs (formatIndexTopology S) (fun _ => Block d)
      (fun v => Block (outputDim (formatIndexTopology S) (fun _ => d) (fun _ => b) v)) i.succ :=
  ⟨fun j => x.2 j, fun w =>
    let h : w.val = 0 := Finset.mem_singleton.mp w.property
    (fun k => x.1 (Fin.cast (by rw [h]; rfl) k))⟩

theorem formatIndexTerminal_dist (i : Fin s)
    (x y : Block b × ((j : S i) → Block d)) :
    dist (formatIndexTerminal S i x) (formatIndexTerminal S i y) ≤ dist x y := by
  rw [Prod.dist_eq]
  apply max_le
  · rw [Prod.dist_eq]
    exact le_max_right _ _
  · apply (dist_pi_le_iff dist_nonneg).2
    intro w
    apply (dist_pi_le_iff dist_nonneg).2
    intro k
    exact (dist_le_pi_dist x.1 y.1 _).trans (by rw [Prod.dist_eq]; exact le_max_left _ _)

private def formatIndexNoterm (x : Fin s → Block d) :
    Inputs (formatIndexTopology S) (fun _ => Block d)
      (fun v => Block (outputDim (formatIndexTopology S) (fun _ => d) (fun _ => b) v)) 0 :=
  ⟨fun i => x i, fun w => (Finset.notMem_empty w.val w.property).elim⟩

private theorem formatIndexNoterm_dist (x y : Fin s → Block d) :
    dist (formatIndexNoterm (b := b) S x) (formatIndexNoterm S y) ≤ dist x y := by
  rw [Prod.dist_eq]
  apply max_le
  · exact (dist_pi_le_iff dist_nonneg).2 fun i => dist_le_pi_dist x y i
  · exact (dist_pi_le_iff dist_nonneg).2 fun w => (Finset.notMem_empty w.val w.property).elim

private def formatDAGBroadcast
    (f : Analog (formatIndexTopology S) (fun _ => d) (fun _ => b))
    (x : Fin s → Block d) : Block b :=
  f 0 (formatIndexNoterm S x)

/-- Center a 607 Lipschitz broadcast by its value at zero. Translation
    leaves the reached computations identical and controls the broadcast
    range by the gain, with no dependence on block width. -/
noncomputable def formatIndexFromDAG
    (f : Analog (formatIndexTopology S) (fun _ => d) (fun _ => b)) :
    IndexCode S d b ℝ ℝ :=
  ⟨fun x => formatDAGBroadcast S f x - formatDAGBroadcast S f 0,
    fun i z => f i.succ (formatIndexTerminal S i (z.1 + formatDAGBroadcast S f 0, z.2))⟩

theorem formatIndexFromDAG_bounds
    (f : Analog (formatIndexTopology S) (fun _ => d) (fun _ => b))
    {L : Fin (s+1) → NNReal} (hL : Gains (formatIndexTopology S) L f)
    {Lmax : NNReal} (hmax : ∀ i : Fin s, L i.succ ≤ Lmax) :
    Measurable (formatIndexFromDAG S f).send ∧
    EncoderBound (formatIndexFromDAG S f) (L 0) ∧
    DecoderGains (formatIndexFromDAG S f) Lmax := by
  have henc : LipschitzWith 1 (formatIndexNoterm (d := d) (b := b) S) :=
    LipschitzWith.of_dist_le_mul fun x y => by
      simpa using formatIndexNoterm_dist (b := b) S x y
  refine ⟨(((hL 0).comp henc).continuous.sub continuous_const).measurable, ?_, ?_⟩
  · intro x hx k
    have h₀ : dist x 0 ≤ 1 := (dist_pi_le_iff zero_le_one).2 fun i =>
      (dist_pi_le_iff zero_le_one).2 fun k => by
        change dist (x i k) 0 ≤ 1
        simpa [Real.dist_eq, abs_of_nonneg (hx i k).1] using (hx i k).2
    have he := ((hL 0).dist_le_mul (formatIndexNoterm S x) (formatIndexNoterm S 0)).trans
      (mul_le_mul_of_nonneg_left ((formatIndexNoterm_dist (b := b) S x 0).trans h₀) (L 0).coe_nonneg)
    change |formatDAGBroadcast S f x k - formatDAGBroadcast S f 0 k| ≤ L 0
    rw [← Real.dist_eq]
    have he' : dist (formatDAGBroadcast S f x) (formatDAGBroadcast S f 0) ≤ (L 0 : ℝ) := by
      change dist (f 0 (formatIndexNoterm S x)) (f 0 (formatIndexNoterm S 0)) ≤ (L 0 : ℝ)
      exact he.trans_eq (mul_one _)
    exact (dist_le_pi_dist _ _ k).trans he'
  · intro i
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have h := (formatIndexTerminal_dist (d := d) (b := b) S i
      (x.1 + formatDAGBroadcast S f 0, x.2) (y.1 + formatDAGBroadcast S f 0, y.2))
    have h' : dist (formatIndexTerminal S i (x.1 + formatDAGBroadcast S f 0, x.2))
        (formatIndexTerminal S i (y.1 + formatDAGBroadcast S f 0, y.2)) ≤ dist x y := by
      simpa only [Prod.dist_eq, dist_add_right] using h
    exact ((hL i.succ).dist_le_mul _ _).trans
      ((mul_le_mul_of_nonneg_left h' (L i.succ).coe_nonneg).trans
        (mul_le_mul_of_nonneg_right (hmax i) dist_nonneg))

theorem formatIndexFromDAG_run
    (f : Analog (formatIndexTopology S) (fun _ => d) (fun _ => b))
    (x : Fin s → Block d) (i : Fin s) :
    (formatIndexFromDAG S f).decode i ((formatIndexFromDAG S f).send x, fun j => x j) =
      run (formatIndexTopology S) f x i.succ := by
  have hzero : run (formatIndexTopology S) f x 0 = formatDAGBroadcast S f x := by
    rw [formatDAGBroadcast, run_ports]
    congr 1
    apply Prod.ext
    · rfl
    funext w
    exact (Finset.notMem_empty w.val w.property).elim
  change f i.succ (formatIndexTerminal S i
    ((formatDAGBroadcast S f x - formatDAGBroadcast S f 0) +
      formatDAGBroadcast S f 0, fun j => x j)) = _
  rw [sub_add_cancel, run_ports]
  congr 1
  apply Prod.ext
  · rfl
  funext w
  have hw : w.val = 0 := Finset.mem_singleton.mp w.property
  have he : w = ⟨0, Finset.mem_singleton_self 0⟩ := Subtype.ext hw
  subst w
  exact hzero.symm

private noncomputable def formatDemandEquiv :
    Fin s ≃ DemandGate (formatIndexTopology S) :=
  Equiv.ofBijective (fun i => ⟨i.succ, rfl⟩) ⟨
    fun _ _ h => Fin.succ_inj.mp (congrArg Subtype.val h), by
      intro v
      obtain ⟨w, hw⟩ := v
      refine Fin.cases ?_ (fun i => ?_) w hw
      · intro h
        simpa [formatIndex_demand_zero] using h
      · intro _
        exact ⟨i, rfl⟩⟩

/-- The 608 normalized loss with the same actual iid source and demand
    convention as the 607 robust region. -/
noncomputable def formatIndexMSE (μ : Measure ℝ) (f : IndexCode S d b ℝ ℝ) : ℝ≥0∞ :=
  ∫⁻ x, (↑(∑ _ : Fin s, d) : ℝ≥0∞)⁻¹ *
    ∑ i : Fin s, ∑ k : Fin d,
      ENNReal.ofReal ((f.decode i (f.send x, fun j => x j) k - x i k)^2)
    ∂iidSource μ (fun _ : Fin s => d)

theorem formatIndexFromDAG_mse (μ : Measure ℝ)
    (f : Analog (formatIndexTopology S) (fun _ => d) (fun _ => b)) :
    formatIndexMSE S μ (formatIndexFromDAG S f) =
      normalizedMSE (formatIndexTopology S) μ f := by
  unfold formatIndexMSE normalizedMSE
  apply lintegral_congr
  intro x
  congr 1
  apply Fintype.sum_equiv (formatDemandEquiv S)
  intro i
  have hi : (formatDemandEquiv S i).val = i.succ := rfl
  have hg : demandGroup (formatIndexTopology S) (formatDemandEquiv S i) = i := rfl
  have hr := formatIndexFromDAG_run S f x i
  change ∑ k : Fin d, ENNReal.ofReal
    ((((formatIndexFromDAG S f).decode i ((formatIndexFromDAG S f).send x, fun j => x j)) k - x i k)^2)
      = _
  rw [hr]
  rfl

/-- Bounded encoder range and receiver gain are fixed through the block
    sequence. The outer closure, as in 607, allows their values to vary. -/
def FormatIndexRMSLimits (μ : Measure ℝ) : Set ℝ :=
  {r | ∃ (R : ℝ) (L : NNReal) (d b : ℕ → ℕ) (f : ∀ j, IndexCode S (d j) (b j) ℝ ℝ),
    0 ≤ R ∧ (∀ j, 0 < d j) ∧ Tendsto d atTop atTop ∧
    (∀ j, Measurable (f j).send ∧ EncoderBound (f j) R ∧ DecoderGains (f j) L) ∧
    Tendsto (fun j => formatIndexMSE S μ (f j)) atTop (𝓝 0) ∧
    Tendsto (fun j => (b j : ℝ)/d j) atTop (𝓝 r)}

def FormatIndexRMSRegion (μ : Measure ℝ) : Set ℝ := closure (FormatIndexRMSLimits S μ)

/-- The precisely equal-source-width slice of a 607 robust construction.
    Normalization uses the common block width, not the sum of user widths. -/
def FormatBalancedDAGLimits (μ : Measure ℝ) : Set ℝ :=
  {r | ∃ (d b : ℕ → ℕ) (L : Fin (s+1) → NNReal)
      (f : ∀ j, Analog (formatIndexTopology S) (fun _ => d j) (fun _ => b j)),
    (∀ j, 0 < d j) ∧ Tendsto d atTop atTop ∧
    (∀ j, Gains (formatIndexTopology S) L (f j)) ∧
    Tendsto (fun j => normalizedMSE (formatIndexTopology S) μ (f j)) atTop (𝓝 0) ∧
    Tendsto (fun j => (b j : ℝ)/d j) atTop (𝓝 r)}

theorem format_balanced_robust_index (μ : Measure ℝ) :
    closure (FormatBalancedDAGLimits S μ) ⊆ FormatIndexRMSRegion S μ := by
  apply closure_mono
  rintro r ⟨d, b, L, f, hd, hD, hL, hM, hR⟩
  let M : NNReal := ∑ i : Fin s, L i.succ
  have hM' (i : Fin s) : L i.succ ≤ M :=
    Finset.single_le_sum (f := fun i : Fin s => L i.succ) (fun _ _ => zero_le)
      (Finset.mem_univ i)
  refine ⟨L 0, M, d, b, fun j => formatIndexFromDAG S (f j), (L 0).coe_nonneg, hd, hD,
    fun j => formatIndexFromDAG_bounds S (f j) (hL j) hM', ?_, hR⟩
  simpa only [formatIndexFromDAG_mse] using hM

#print axioms Network.formatIndexFromDAG_mse
#print axioms Network.format_balanced_robust_index

#print axioms Network.formatIndexFromDAG_bounds
#print axioms Network.formatIndexFromDAG_run

end Network
