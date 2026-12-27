import Network.SlidingUpper
import Network.LowerRadix

namespace Network

open Filter Set MeasureTheory
open scoped ENNReal _root_.Topology

variable {s n : ℕ} (G : Topology s n) {K : Set ℝ} (T : SeparatedPartitions K)
    {μ : Measure ℝ} [IsProbabilityMeasure μ]

/-- Each group of nonzero limiting rate eventually has a positive share
    of the full MSE denominator. The share works for all such groups. -/
private theorem active_shares {N : ℕ → ℝ} {D : ℕ → Fin s → ℕ} {z : Fin s → ℝ}
    (hN : ∀ j, 0 < N j) (ht : Tendsto N atTop atTop)
    (hd : ∀ i, Tendsto (fun j => (D j i : ℝ) / N j) atTop (𝓝 (z i))) (B : ℕ) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ᶠ j in atTop, ∀ i, z i ≠ 0 →
      B < D j i ∧ τ * (∑ a, D j a : ℕ) ≤ D j i := by
  have hpos (i : Fin s) (hi : z i ≠ 0) : 0 < z i :=
    lt_of_le_of_ne (ge_of_tendsto (hd i) (Eventually.of_forall fun j =>
      div_nonneg (Nat.cast_nonneg _) (hN j).le)) (Ne.symm hi)
  have hz : Tendsto (fun j => (↑(∑ a, D j a : ℕ) : ℝ) / N j) atTop (𝓝 (∑ a, z a)) := by
    simpa only [Nat.cast_sum,Finset.sum_div] using
      tendsto_finsetSum Finset.univ (fun i _ => hd i)
  have hsmall : ∀ᶠ b : ℕ in atTop, ∀ i, z i ≠ 0 → 1 / ((b : ℝ)+1) * (∑ a, z a) < z i := by
    apply eventually_all.mpr
    intro i
    by_cases hi : z i = 0
    · simp [hi]
    have hh := tendsto_one_div_add_atTop_nhds_zero_nat.mul_const (∑ a, z a)
    rw [zero_mul] at hh
    exact (hh.eventually (gt_mem_nhds (hpos i hi))).mono fun _ h _ => h
  obtain ⟨b,hb⟩ := hsmall.exists
  let τ := 1 / ((b : ℝ)+1)
  refine ⟨τ,by unfold τ; positivity,eventually_all.mpr fun i => ?_⟩
  by_cases hi : z i = 0
  · simp [hi]
  have htop : Tendsto (fun j => (D j i : ℝ)) atTop atTop := by
    apply ((hd i).pos_mul_atTop (hpos i hi) ht).congr
    exact fun j => div_mul_cancel₀ _ (hN j).ne'
  have hh := ((hd i).sub (hz.const_mul τ)).eventually (lt_mem_nhds (sub_pos.mpr (hb i hi)))
  filter_upwards [htop.eventually_gt_atTop (B : ℝ), hh] with j h1 h2
  intro _
  refine ⟨by exact_mod_cast h1,?_⟩
  apply (div_le_div_iff_of_pos_right (hN j)).mp
  rw [mul_div_assoc]
  exact (sub_pos.mp h2).le

private noncomputable def outerWidth (u k z : ℝ) (d : ℕ) : ℕ :=
  if z = 0 then 0 else ⌊(d : ℝ)*(u*k)⌋₊

private theorem outerWidth_limit {N : ℕ → ℝ} {d : ℕ → ℕ} {u k z : ℝ}
    (hu : 0 < u) (hk : 0 < k) (hN : ∀ j, 0 < N j) (ht : Tendsto N atTop atTop)
    (hd : Tendsto (fun j => (d j : ℝ) / N j) atTop (𝓝 z)) :
    Tendsto (fun j => (outerWidth u k z (d j) : ℝ) / (k * N j)) atTop (𝓝 (u*z)) := by
  by_cases h : z = 0
  · simp [outerWidth,h]
  have hh := scaled_slot_tendsto (y := fun j => (outerWidth u k z (d j) : ℝ))
    (x := fun j => (d j : ℝ)) (inv_pos.mpr hk) (inv_pos.mpr hu) hN ht hd
  simp only [inv_inv, ← mul_inv, div_inv_eq_mul] at hh
  rw [show (fun j => (outerWidth u k z (d j) : ℝ) / (k * N j)) =
      fun j => (outerWidth u k z (d j) : ℝ) / (N j * k) by funext j; rw [mul_comm k]]
  apply hh
  intro j
  simp only [outerWidth,ite_eq_right h]
  exact Nat.abs_floor_sub_le (by positivity)

set_option maxHeartbeats 1400000 in
/-- 607 §3.1. The fixed gains select one quantizer and one depth window
    before the spatial limit. Only the binary message lengths and the
    selected raw input books vary along the tail of the sequence. -/
theorem robust_to_discrete_slack (hK : MeasurableSet K) (hμ : μ Kᶜ = 0)
    {u : ℝ} (hu : 0 < u) (hu' : u < slidingDimension T μ hμ)
    {z : Rate G} (hz : z ∈ RobustLimits G μ) :
    scaleSource G u z ∈ DiscreteVanishingLimits G := by
  obtain ⟨D,b,N,L,F,hN,ht,hL,herr,hrate⟩ := hz
  let M : ℝ := 1 + ∑ v, 2*(L v : ℝ)
  have hM : 1 ≤ M := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => by positivity)
  have hLM (v : Fin n) : 2*(L v : ℝ) ≤ M :=
    (Finset.single_le_sum (fun i _ => show 0 ≤ 2*(L i : ℝ) by positivity)
      (Finset.mem_univ v)).trans (le_add_of_nonneg_left zero_le_one)
  obtain ⟨l,m,k,hk,hp,he⟩ := lower_window_radix T hμ (one_le_pow₀ hM (n := n)) hu hu'
  have hk' : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  let A (j : ℕ) (i : Fin s) := outerWidth u k (z.1 i) (D j i)
  let c (j : ℕ) (w : Fin n) := k * b j w
  have hrate₁ : ∀ i, Tendsto (fun j => (D j i : ℝ) / N j) atTop (𝓝 (z.1 i)) :=
    tendsto_pi_nhds.mp hrate.fst_nhds
  have hrate₂ : ∀ w : Wire G, Tendsto (fun j => (b j w : ℝ) / N j) atTop (𝓝 (z.2 w)) :=
    tendsto_pi_nhds.mp hrate.snd_nhds
  obtain ⟨τ,hτ,hd⟩ := active_shares hN ht hrate₁ (16*T.branching^m)
  have hcodes : ∀ᶠ j in atTop, ∃ g : Discrete G (A j) (c j) 2 2,
      ENNReal.ofReal (binaryBlockError G g) ≤
        windowErrorConstant T s l m τ * normalizedMSE G μ (F j) := by
    filter_upwards [hd] with j hj
    have hi (i : Fin s) (ha : A j i ≠ 0) : z.1 i ≠ 0 := by
      intro h
      exact ha (by simp [A,outerWidth,h])
    have hfit (i : Fin s) : bookFits T μ l m (D j i) (A j i) := by
      by_cases ha : A j i = 0
      · exact Or.inl ha
      have hi' := hi i ha
      refine Or.inr ⟨(hj i hi').1.le,?_⟩
      have hfloor : (A j i : ℝ) ≤ (D j i : ℝ)*(u*k) := by
        simp only [A,outerWidth,ite_eq_right hi']
        exact Nat.floor_le (by positivity)
      have hlog := Real.log_pos (by norm_num : (1 : ℝ) < 2)
      refine (mul_le_mul_of_nonneg_right hfloor hlog.le).trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _)
    have hw (v : Fin n) (_ : G.demand v = none) :
        (2 * windowBudget T (M^n) m + 1)^b j v ≤ 2^c j v := by
      unfold c
      rw [pow_mul]
      exact Nat.pow_le_pow_left hp _
    exact finite_window_to_binary T G hK hμ (F j) (hL j) hM hLM hfit hw hτ
      (fun i ha => ⟨Nat.zero_lt_of_lt (hj i (hi i ha)).1,(hj i (hi i ha)).2⟩)
  obtain ⟨j₀,hgood⟩ := eventually_atTop.mp hcodes
  let φ (j : ℕ) := j+j₀
  have hφ : Tendsto φ atTop atTop := tendsto_add_atTop_nat _
  choose g hg using fun j => hgood (φ j) (Nat.le_add_left j₀ j)
  refine ⟨A ∘ φ,c ∘ φ,fun j => k * N (φ j),g,fun j => mul_pos hk' (hN _),
    (ht.comp hφ).const_mul_atTop hk',?_,?_⟩
  · have hupper := ENNReal.Tendsto.const_mul (a := windowErrorConstant T s l m τ)
      (herr.comp hφ) (Or.inr (windowErrorConstant_finite T hτ s l m))
    rw [mul_zero] at hupper
    have hsmall : Tendsto (fun j => ENNReal.ofReal (binaryBlockError G (g j))) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper (fun _ => zero_le) hg
    have hnonneg (j : ℕ) : 0 ≤ binaryBlockError G (g j) := by
      unfold binaryBlockError
      positivity
    simpa only [Function.comp_def, ENNReal.toReal_ofReal (hnonneg _), ENNReal.toReal_zero]
      using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hsmall
  · apply Tendsto.prodMk_nhds
    · exact tendsto_pi_nhds.mpr fun i =>
        (outerWidth_limit hu hk' hN ht (d := fun j => D j i) (hrate₁ i)).comp hφ
    · apply tendsto_pi_nhds.mpr
      intro w
      apply ((hrate₂ w).comp hφ).congr
      intro j
      simp only [Function.comp_apply,c,Nat.cast_mul,mul_div_mul_left _ _ hk'.ne']

/-- The converse first sends the strict source multiplier to its endpoint,
    then takes the outer closure over all sequences of fixed gain. -/
theorem sliding_robust_converse (hK : MeasurableSet K) (hμ : μ Kᶜ = 0)
    (hpos : 0 < slidingDimension T μ hμ) :
    RobustRegion G μ ⊆ (scaleSource G (slidingDimension T μ hμ)) ⁻¹' DiscreteVanishingRegion G := by
  let α := slidingDimension T μ hμ
  have hc : IsClosed (DiscreteVanishingRegion G) := isClosed_closure
  apply closure_minimal _ (hc.preimage (continuous_scaleSource G α))
  intro z hz
  have h : MapsTo (fun u : ℝ => scaleSource G u z) (Ioo 0 α) (DiscreteVanishingLimits G) :=
    fun _ hu => robust_to_discrete_slack G T hK hμ hu.1 hu.2 hz
  have hmem : α ∈ closure (Ioo 0 α) := by
    rw [closure_Ioo hpos.ne]
    exact ⟨hpos.le, le_rfl⟩
  exact h.closure (continuous_scaleSource_parameter G z) hmem

/-- Theorem 2 of 607, positive sliding entropy dimension. The two regions
    use independent scalar samples and uniform binary messages respectively.
    Only the source rates change. -/
theorem sliding_robust_region (hK : IsCompact K) (hμ : μ Kᶜ = 0)
    (hpos : 0 < slidingDimension T μ hμ) :
    RobustRegion G μ = (scaleSource G (slidingDimension T μ hμ)) ⁻¹' DiscreteVanishingRegion G :=
  Set.Subset.antisymm (sliding_robust_converse G T hK.measurableSet hμ hpos)
    (sliding_robust_achievability G T hK hμ hpos)

#print axioms Network.robust_to_discrete_slack
#print axioms Network.sliding_robust_converse
#print axioms Network.sliding_robust_region

end Network
