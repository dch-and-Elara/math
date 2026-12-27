import Network.FormatPureRMSEquality

namespace Network

open Set Filter MeasureTheory
open scoped _root_.Topology

variable {s n : ℕ} {G : Topology s n}

private theorem format_pure_round_ratio {a : ℝ} (ha : 0 ≤ a) :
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

set_option maxHeartbeats 450000 in
/-- A finite unit-source routing certificate suffices for all nonnegative
    budgets at upper information dimension zero. The finite code is used
    only to route the messages, independently of the compact law. -/
theorem format_pure_zero_routed_region {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Icc (0:ℝ) 1)ᶜ = 0) (P : FormatPureSources G) (hα : formatUpperInfoDimension μ = 0)
    {c : Fin n → ℕ} (f : Discrete G (fun _ => 1) c 2 2) (hf : ZeroError G f) :
    FormatPureRMSRegion P μ = {z | (∀ i, 0 ≤ z.1 i) ∧ ∀ w, 0 ≤ z.2 w} := by
  classical
  apply le_antisymm
  · have hclosed : IsClosed {z : Rate G | (∀ i, 0 ≤ z.1 i) ∧ ∀ w, 0 ≤ z.2 w} := by
      have he : {z : Rate G | (∀ i, 0 ≤ z.1 i) ∧ ∀ w, 0 ≤ z.2 w} =
        (⋂ i : Fin s, (fun z : Rate G => z.1 i) ⁻¹' Ici 0) ∩
        (⋂ w : Wire G, (fun z : Rate G => z.2 w) ⁻¹' Ici 0) := by ext z; simp
      rw [he]
      exact (isClosed_iInter fun i => isClosed_Ici.preimage ((continuous_apply i).comp continuous_fst)).inter
        (isClosed_iInter fun w => isClosed_Ici.preimage ((continuous_apply w).comp continuous_snd))
    apply closure_minimal _ hclosed
    rintro z ⟨d,b,N,R,L,F,_,hN,_,_,_,hz⟩
    refine ⟨fun i => ?_,fun w => ?_⟩
    · exact le_of_tendsto_of_tendsto' tendsto_const_nhds ((continuous_apply i).continuousAt.tendsto.comp
        (continuous_fst.continuousAt.tendsto.comp hz)) (fun j => div_nonneg (Nat.cast_nonneg _) (hN j).le)
    · exact le_of_tendsto_of_tendsto' tendsto_const_nhds ((continuous_apply w).continuousAt.tendsto.comp
        (continuous_snd.continuousAt.tendsto.comp hz)) (fun j => div_nonneg (Nat.cast_nonneg _) (hN j).le)
  · intro z hz
    have hstrict (z : Rate G) (hzs : ∀ i, 0 ≤ z.1 i) (hzw : ∀ w, 0 < z.2 w) :
        z ∈ FormatPureRMSRegion P μ := by
      let C := 1 + ∑ i, ⌈z.1 i⌉₊
      let q : ℝ := 1 + ∑ w : Wire G, (C:ℝ)*c w / z.2 w
      have hterm (w : Wire G) : 0 ≤ (C:ℝ)*c w / z.2 w :=
        div_nonneg (by positivity) (hzw w).le
      have hq : 0 < q := by
        dsimp [q]
        exact add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun w _ => hterm w)
      have hC (i : Fin s) : z.1 i ≤ (C:ℝ) := by
        apply (Nat.le_ceil _).trans
        exact_mod_cast (Finset.single_le_sum (f := fun j => ⌈z.1 j⌉₊)
          (fun j _ => Nat.zero_le _) (Finset.mem_univ i)).trans (Nat.le_add_left _ _)
      have hW (w : Wire G) : (C:ℝ)*c w ≤ q*z.2 w := by
        apply (div_le_iff₀ (hzw w)).mp
        exact (Finset.single_le_sum (f := fun v : Wire G => (C:ℝ)*c v / z.2 v)
          (fun j _ => hterm j) (Finset.mem_univ w)).trans (by dsimp [q]; linarith)
      let D (k : ℕ) i := ⌈z.1 i*((k:ℝ)+1)⌉₊
      let B (k : ℕ) v := if h : G.demand v = none then ⌈(q*z.2 ⟨v,h⟩)*((k:ℝ)+1)⌉₊ else 0
      let M (k : ℕ) := C*(k+1)
      have hfit (k : ℕ) : ∃ g : Discrete G (D k) (B k) 2 2, ZeroError G g := by
        apply discrete_resize G (discreteParallel G f (M k)) (discreteParallel_exact G f hf (M k))
        · intro i
          apply Nat.pow_le_pow_right (by decide)
          change ⌈z.1 i*((k:ℝ)+1)⌉₊ ≤ M k * 1
          rw [mul_one,Nat.ceil_le]
          simp only [M,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
          exact mul_le_mul_of_nonneg_right (hC i) (add_nonneg (Nat.cast_nonneg k) zero_le_one)
        · intro v hv
          apply Nat.pow_le_pow_right (by decide)
          simp only [B,dite_eq_left hv]
          have hm : ((M k*c v : ℕ):ℝ) ≤ (q*z.2 ⟨v,hv⟩)*((k:ℝ)+1) := by
            simp only [M,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
            rw [mul_right_comm]
            exact mul_le_mul_of_nonneg_right (hW ⟨v,hv⟩) (by positivity)
          exact_mod_cast hm.trans (Nat.le_ceil _)
      choose g hg using hfit
      let U (k : ℕ) : Rate G := ((normalized G (D k) (B k) ((k:ℝ)+1)).1,
        fun w => q⁻¹ * (normalized G (D k) (B k) ((k:ℝ)+1)).2 w)
      have hU (k : ℕ) : U k ∈ FormatPureRMSRegion P μ :=
        format_pure_zero_positive_budgets hμ P hα (g k) (hg k) (by positivity) (inv_pos.mpr hq)
      have ht : Tendsto U atTop (𝓝 z) := by
        apply Tendsto.prodMk_nhds
        · exact tendsto_pi_nhds.mpr fun i => format_pure_round_ratio (hzs i)
        · apply tendsto_pi_nhds.mpr
          intro w
          have hb := (format_pure_round_ratio (mul_nonneg hq.le (hzw w).le)).const_mul q⁻¹
          rw [← mul_assoc,inv_mul_cancel₀ hq.ne',one_mul] at hb
          simpa only [U,normalized,B,dite_eq_left w.property] using hb
      exact isClosed_closure.mem_of_tendsto ht (Eventually.of_forall hU)
    let shift (t : ℝ) : Rate G := (z.1,fun w => z.2 w+t)
    have hm : MapsTo shift (Ioi 0) (FormatPureRMSRegion P μ) := fun _ ht =>
      hstrict _ hz.1 fun w => add_pos_of_nonneg_of_pos (hz.2 w) ht
    have hc : Continuous shift := continuous_const.prodMk
      (continuous_pi fun _ => continuous_const.add continuous_id)
    have h0 : (0:ℝ) ∈ closure (Ioi 0) := by rw [closure_Ioi]; exact show (0:ℝ) ≤ 0 from le_rfl
    have hx := hm.closure hc h0
    simpa only [shift,add_zero,Prod.mk.eta,FormatPureRMSRegion,closure_closure] using hx

#print axioms Network.format_pure_zero_routed_region

end Network
