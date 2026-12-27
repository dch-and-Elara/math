import Network.ChunkLimits

namespace Network

open Filter Set MeasureTheory
open scoped _root_.Topology

variable {s n : ℕ} (G : Topology s n) {K : Set ℝ} (T : SeparatedPartitions K)
    {μ : Measure ℝ} [IsProbabilityMeasure μ]

set_option maxHeartbeats 1400000 in
/-- 607 §3.2. A single strict rate slack fixes the chunk length, wire radix
    and local gain before passage to the growing spatial sequence. -/
theorem discrete_vanishing_to_robust_limits (hK : IsCompact K) (hμ : μ Kᶜ = 0)
    {v : ℝ} (hv : slidingDimension T μ hμ < v) {u : Rate G}
    (hu : u ∈ DiscreteVanishingLimits G) : scaleSource G v⁻¹ u ∈ RobustLimits G μ := by
  obtain ⟨d,b,N,f,hN,ht,herr,hrate⟩ := hu
  have hv0 := (slidingDimension_nonneg T hμ).trans_lt hv
  obtain ⟨m,k,hk,hρ,hM,hstart,hent⟩ := sliding_radix T hμ hv
  have hk' : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  let a (j : ℕ) (i : Fin s) := spatialWidth v k (u.1 i) (d j i)
  let c (j : ℕ) (w : Fin n) := ⌈(b j w : ℝ) / k⌉₊
  have hrate₁ := tendsto_pi_nhds.mp hrate.fst_nhds
  have hrate₂ := tendsto_pi_nhds.mp hrate.snd_nhds
  have ha (i : Fin s) : ((∀ j, a j i = 0) ∨ Tendsto (fun j => a j i) atTop atTop) ∧
      Tendsto (fun j => (a j i : ℝ) / (N j / k)) atTop (𝓝 (v⁻¹ * u.1 i)) :=
    spatialWidth_limit hk' hv0 hN ht (d := fun j => d j i) (hrate₁ i)
  have hsz : 0 < T.size 0 := Nat.zero_lt_of_lt (T.label 0 0).isLt
  have hslot (j : ℕ) (i : Fin s) :=
    stream_source_budget hv0 hk hsz hstart (spatialWidth_le hv0 hk' (u.1 i) (d j i))
  let risk (j : ℕ) := chunkRisk T m 1 (a j) + binaryBlockError G (f j)
  have hris : Tendsto risk atTop (𝓝 0) := by
    simpa only [risk,add_zero] using
      (chunkRisk_tendsto T m a (fun i => (ha i).1)).add herr
  have hs (j : ℕ) : Nonempty (ChunkSchedule G (f j) T μ (a j) m (risk j)) :=
    make_schedule G (f j) T hμ m zero_lt_one hent
      (fun i => (hslot j i).1) (fun i => (hslot j i).2)
  have hw (j : ℕ) (w : Fin n) (_ : G.demand w = none) : 2^b j w ≤ (2^k)^c j w := by
    rw [← pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    have h : (b j w : ℝ) ≤ (c j w : ℝ) * k := (div_le_iff₀ hk').mp (Nat.le_ceil _)
    rw [Nat.mul_comm]
    exact_mod_cast h
  refine schedules_to_robust G T hK hμ hρ hM d a b c (fun j => N j / k) risk f
    (fun j => (hs j).some) hw (fun j => div_pos (hN j) hk') (ht.atTop_div_const hk') hris ?_
  apply Tendsto.prodMk_nhds
  · exact tendsto_pi_nhds.mpr fun i => (ha i).2
  · apply tendsto_pi_nhds.mpr
    intro w
    have h := scaled_slot_tendsto (v := 1) (x := fun j => (b j w : ℝ)) (y := fun j => (c j w : ℝ))
      hk' zero_lt_one hN ht (u := u.2 w) (hrate₂ w)
    simp only [inv_one,one_mul] at h
    apply h
    intro j
    rw [abs_le]
    have hlo : (b j w : ℝ) / k ≤ (c j w : ℝ) := Nat.le_ceil _
    have hup : (c j w : ℝ) < (b j w : ℝ) / k + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    constructor <;> linarith

theorem discrete_vanishing_to_robust_slack (hK : IsCompact K) (hμ : μ Kᶜ = 0)
    {v : ℝ} (hv : slidingDimension T μ hμ < v) {u : Rate G}
    (hu : u ∈ DiscreteVanishingRegion G) : scaleSource G v⁻¹ u ∈ RobustRegion G μ := by
  have h : MapsTo (scaleSource G v⁻¹) (DiscreteVanishingLimits G) (RobustLimits G μ) :=
    fun _ => discrete_vanishing_to_robust_limits G T hK hμ hv
  exact h.closure (continuous_scaleSource G _) hu

/-- The achievability inclusion of Theorem 2 on any compact scalar support
    equipped with the stated separated partitions, including zero-rate groups. -/
theorem sliding_robust_achievability (hK : IsCompact K) (hμ : μ Kᶜ = 0)
    (hpos : 0 < slidingDimension T μ hμ) :
    (scaleSource G (slidingDimension T μ hμ)) ⁻¹' DiscreteVanishingRegion G ⊆ RobustRegion G μ := by
  let α := slidingDimension T μ hμ
  intro z hz
  let u := scaleSource G α z
  have h : MapsTo (fun v : ℝ => scaleSource G v⁻¹ u) (Ioi α) (RobustRegion G μ) :=
    fun _ hv => discrete_vanishing_to_robust_slack G T hK hμ hv hz
  have hc : ContinuousAt (fun v : ℝ => scaleSource G v⁻¹ u) α :=
    (continuous_scaleSource_parameter G u).continuousAt.comp
      (continuous_id.continuousAt.inv₀ hpos.ne')
  have ha : α ∈ closure (Ioi α) := by rw [closure_Ioi]; exact show α ≤ α from le_rfl
  have hm := hc.continuousWithinAt.mem_closure ha h
  change scaleSource G α⁻¹ (scaleSource G α z) ∈ closure (closure (RobustLimits G μ)) at hm
  rwa [closure_closure, scaleSource_mul, inv_mul_cancel₀ hpos.ne', scaleSource_one] at hm

/-- Zero sliding dimension permits every strictly positive rescaling of the
    budgets of a feasible finite binary diagram. -/
theorem sliding_zero_positive_budgets (hK : IsCompact K) (hμ : μ Kᶜ = 0)
    (hz : slidingDimension T μ hμ = 0) {d : Fin s → ℕ} {b : Fin n → ℕ}
    (f : Discrete G d b 2 2) (hf : ZeroError G f) {N ε : ℝ}
    (hN : 0 < N) (hε : 0 < ε) :
    ((normalized G d b N).1, fun w => ε * (normalized G d b N).2 w) ∈ RobustRegion G μ := by
  have hdisc : normalized G d b (N/ε) ∈ DiscreteRegion G :=
    subset_closure ⟨d,b,N/ε,div_pos hN hε,f,hf,rfl⟩
  have h := discrete_vanishing_to_robust_slack G T hK hμ (v := ε) (by rwa [hz])
    (discreteRegion_subset_vanishing G hdisc)
  have he : scaleSource G ε⁻¹ (normalized G d b (N/ε)) =
      ((normalized G d b N).1, fun w => ε * (normalized G d b N).2 w) := by
    apply Prod.ext <;> funext i <;> simp only [scaleSource, normalized] <;> field_simp
  exact he ▸ h

#print axioms Network.discrete_vanishing_to_robust_limits
#print axioms Network.sliding_robust_achievability
#print axioms Network.sliding_zero_positive_budgets

end Network
