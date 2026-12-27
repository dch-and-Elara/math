import Network.ZeroInfoRoutes

namespace Network

open Set Filter MeasureTheory
open scoped _root_.Topology

variable {s n : ℕ} {G : Topology s n}

private theorem round_ratio {a : ℝ} (ha : 0 ≤ a) :
    Tendsto (fun j : ℕ => (⌈a*((j:ℝ)+1)⌉₊ : ℝ)/((j:ℝ)+1)) atTop (𝓝 a) := by
  have hε := tendsto_one_div_add_atTop_nhds_zero_nat.const_add a
  rw [add_zero] at hε
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hε
  · intro j
    exact (le_div_iff₀ (by positivity)).mpr (Nat.le_ceil _)
  · intro j
    have hp : 0 < (j:ℝ)+1 := by positivity
    apply (div_le_iff₀ hp).mpr
    rw [add_mul,div_mul_cancel₀ _ hp.ne']
    exact (Nat.ceil_lt_add_one (mul_nonneg ha hp.le)).le

private noncomputable def roundSource (z : Rate G) (k : ℕ) (i : Fin s) : ℕ :=
  ⌈z.1 i*((k:ℝ)+1)⌉₊

private noncomputable def roundWire (z : Rate G) (k : ℕ) (v : Fin n) : ℕ :=
  if h : G.demand v = none then ⌈z.2 ⟨v,h⟩*((k:ℝ)+1)⌉₊ else 0

private theorem round_rate (z : Rate G) (hz : z ∈ nonnegativeRates G) :
    Tendsto (fun k : ℕ => normalized G (roundSource z k) (roundWire z k) ((k:ℝ)+1))
      atTop (𝓝 z) := by
  apply Tendsto.prodMk_nhds
  · exact tendsto_pi_nhds.mpr fun i => round_ratio (hz.1 i)
  · apply tendsto_pi_nhds.mpr
    intro w
    simpa only [normalized,roundWire,dite_eq_left w.property] using round_ratio (hz.2 w)

private theorem normalizer_grows : Tendsto (fun k : ℕ => (k:ℝ)+1) atTop atTop :=
  tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop

theorem format_pure_point_limits (P : FormatPureSources G) (a : ℝ) :
    nonnegativeRates G ⊆ FormatPureRMSLimits P (Measure.dirac a) := by
  intro z hz
  let F (k : ℕ) : Analog G (roundSource z k) (roundWire z k) :=
    fun v _ _ => if (G.demand v).isSome then a else 0
  have ha (k : ℕ) : FormatPureAdmissible P 0 (fun _ => 0) (F k) := by
    constructor
    · intro v hv
      simp only [F,P.wire v hv,Option.isSome_none,Bool.false_eq_true,ite_false]
      exact ⟨measurable_const, fun _ => by change ‖(0 : Block _)‖ ≤ 0; simp⟩
    · exact fun _ _ => LipschitzWith.const _
  have he (k : ℕ) : Exact G {a} (F k) := by
    intro x hx v i hv
    funext j
    simpa [run_ports,F,hv,wanted] using (hx i (Fin.cast (by simp [outputDim,hv]) j)).symm
  refine ⟨roundSource z,roundWire z,(fun k => (k:ℝ)+1),0,(fun _ => 0),F,le_rfl,
    (fun _ => by positivity), normalizer_grows,ha,?_,round_rate z hz⟩
  have hm (k : ℕ) : normalizedMSE G (Measure.dirac a) (F k) = 0 :=
    normalizedMSE_exact G (measurableSet_singleton a) (by simp) _ (he k)
  simp only [hm,tendsto_const_nhds]

theorem format_pure_point_region (P : FormatPureSources G) (a : ℝ) :
    FormatPureRMSRegion P (Measure.dirac a) = nonnegativeRates G :=
  le_antisymm (formatPureRMSRegion_nonnegative P _) (fun _ hz =>
    subset_closure (format_pure_point_limits P a hz))

/-- Empty binary messages can be delivered on every DAG, for every
nonnegative wire-rate vector. -/
theorem zero_source_discrete_limits (z : Rate G) (hz : z ∈ nonnegativeRates G) :
    scaleSource G 0 z ∈ DiscreteVanishingLimits G := by
  have hround : ∀ k, roundSource (scaleSource G 0 z) k = 0 := by
    intro k
    funext i
    simp [roundSource,scaleSource]
  let F (k : ℕ) : Discrete G (roundSource (scaleSource G 0 z) k) (roundWire (scaleSource G 0 z) k) 2 2 :=
    fun v _ _ => ⟨0, by cases h : G.demand v <;> simp [outputBase,h]⟩
  have he (k : ℕ) : ZeroError G (F k) := by
    intro x v i hv
    apply (demandLabels G hv).injective
    have hdim : roundSource (scaleSource G 0 z) k i = 0 := congrFun (hround k) i
    funext j
    exact Fin.elim0 (Fin.cast hdim j)
  refine ⟨_,_,(fun k => (k:ℝ)+1),F,(fun _ => by positivity),normalizer_grows,?_,round_rate _ ?_⟩
  · simp only [binaryBlockError_exact G _ (he _),tendsto_const_nhds]
  · exact ⟨fun i => by simp [scaleSource],hz.2⟩

/-- Achievability on the face allowing positive rates exactly at groups
that can reach every terminal requesting that group. -/
theorem format_pure_zero_reachable_achievable {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (P : FormatPureSources G) (hμ : μ (Icc (0:ℝ) 1)ᶜ = 0) (hα : formatUpperInfoDimension μ = 0) :
    reachableRates G ⊆ FormatPureRMSRegion P μ := by
  classical
  let d (i : Fin s) := if Routable G i then 1 else 0
  have hd (i : Fin s) (hi : 0 < d i) : Routable G i := by
    by_contra h
    simp [d,h] at hi
  intro z hz
  have strict (z : Rate G) (hz : z ∈ reachableRates G) (hzw : ∀ w, 0 < z.2 w) :
      z ∈ FormatPureRMSRegion P μ := by
    let C := 1 + ∑ i, ⌈z.1 i⌉₊
    let c : Fin n → ℕ := fun _ => Fintype.card ((i : Fin s) × Fin (d i))
    let q : ℝ := 1 + ∑ w : Wire G, (C:ℝ)*c w / z.2 w
    have hterm (w : Wire G) : 0 ≤ (C:ℝ)*c w / z.2 w :=
      div_nonneg (by positivity) (hzw w).le
    have hq : 0 < q := add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun w _ => hterm w)
    have hC (i : Fin s) : z.1 i ≤ (C:ℝ) := by
      apply (Nat.le_ceil _).trans
      exact_mod_cast (Finset.single_le_sum (f := fun j => ⌈z.1 j⌉₊)
        (fun j _ => Nat.zero_le _) (Finset.mem_univ i)).trans (Nat.le_add_left _ _)
    have hW (w : Wire G) : (C:ℝ)*c w ≤ q*z.2 w := by
      apply (div_le_iff₀ (hzw w)).mp
      exact (Finset.single_le_sum (f := fun v : Wire G => (C:ℝ)*c v / z.2 v)
        (fun j _ => hterm j) (Finset.mem_univ w)).trans (by dsimp [q]; linarith)
    let D := roundSource z
    let B := roundWire (z.1,fun w => q*z.2 w)
    let M (k : ℕ) := C*(k+1)
    let f' : Discrete G d c 2 2 := routeCode G
    have hf' : ZeroError G f' := routeCode_exact G hd
    have fit (k : ℕ) : ∃ g : Discrete G (D k) (B k) 2 2, ZeroError G g := by
      apply discrete_resize G (discreteParallel G f' (M k)) (discreteParallel_exact G f' hf' (M k))
      · intro i
        apply Nat.pow_le_pow_right (by decide)
        by_cases hi : Routable G i
        · simp only [D,roundSource,d,ite_eq_left hi,mul_one,Nat.ceil_le]
          dsimp [M]
          push_cast
          exact mul_le_mul_of_nonneg_right (hC i) (by positivity)
        · simp [D,roundSource,hz.2 i hi,d,hi]
      · intro v hv
        apply Nat.pow_le_pow_right (by decide)
        simp only [B,roundWire,dite_eq_left hv]
        have hm : ((M k*c v : ℕ):ℝ) ≤ (q*z.2 ⟨v,hv⟩)*((k:ℝ)+1) := by
          simp only [M,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
          rw [mul_right_comm]
          exact mul_le_mul_of_nonneg_right (hW ⟨v,hv⟩) (by positivity)
        exact_mod_cast hm.trans (Nat.le_ceil _)
    choose g hg using fit
    let U (k : ℕ) : Rate G := ((normalized G (D k) (B k) ((k:ℝ)+1)).1,
      fun w => q⁻¹ * (normalized G (D k) (B k) ((k:ℝ)+1)).2 w)
    have hU (k : ℕ) : U k ∈ FormatPureRMSRegion P μ :=
      format_pure_zero_positive_budgets hμ P hα (g k) (hg k) (by positivity) (inv_pos.mpr hq)
    have ht : Tendsto U atTop (𝓝 z) := by
      apply Tendsto.prodMk_nhds
      · exact tendsto_pi_nhds.mpr fun i => round_ratio (hz.1.1 i)
      · apply tendsto_pi_nhds.mpr
        intro w
        have hb := (round_ratio (mul_nonneg hq.le (hzw w).le)).const_mul q⁻¹
        rw [← mul_assoc,inv_mul_cancel₀ hq.ne',one_mul] at hb
        simpa only [U,normalized,B,roundWire,dite_eq_left w.property] using hb
    exact isClosed_closure.mem_of_tendsto ht (Eventually.of_forall hU)
  let shift (t : ℝ) : Rate G := (z.1,fun w => z.2 w+t)
  have hm : MapsTo shift (Ioi 0) (FormatPureRMSRegion P μ) := by
    intro t ht
    exact strict _ ⟨⟨hz.1.1,fun w => add_nonneg (hz.1.2 w) (le_of_lt ht)⟩,hz.2⟩
      (fun w => add_pos_of_nonneg_of_pos (hz.1.2 w) ht)
  have hc : Continuous shift := continuous_const.prodMk
    (continuous_pi fun _ => continuous_const.add continuous_id)
  have h0 : (0:ℝ) ∈ closure (Ioi 0) := by rw [closure_Ioi]; exact show (0 : ℝ) ≤ 0 from le_rfl
  simpa only [shift,add_zero,Prod.mk.eta,FormatPureRMSRegion,closure_closure] using hm.closure hc h0

#print axioms Network.format_pure_point_region
#print axioms Network.format_pure_zero_reachable_achievable

end Network
