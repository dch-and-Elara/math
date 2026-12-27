import Network.SourceVectorMesh

namespace Network.Source
open Filter Set MeasureTheory
open scoped ENNReal NNReal _root_.Topology

variable {s : ℕ} {S : SideInfo s} {K : Set ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]

private theorem active_widths {N : ℕ → ℝ} {d : ℕ → Fin s → ℕ} {a : Fin s → ℝ}
    (hN : ∀ j, 0 < N j) (hNt : Tendsto N atTop atTop)
    (hd : ∀ i, Tendsto (fun j => (d j i : ℝ)/N j) atTop (𝓝 (a i))) :
    ∃ σ > (0:ℝ), ∀ B : ℕ, ∀ᶠ j in atTop, ∀ i, a i ≠ 0 →
      B < d j i ∧ σ*(∑ k, d j k : ℕ) ≤ d j i := by
  have hpos (i : Fin s) (hi : a i ≠ 0) : 0 < a i :=
    lt_of_le_of_ne (ge_of_tendsto (hd i) (Eventually.of_forall fun j =>
      div_nonneg (Nat.cast_nonneg _) (hN j).le)) hi.symm
  have hs : Tendsto (fun j => (↑(∑ k, d j k : ℕ) : ℝ)/N j) atTop (𝓝 (∑ i, a i)) := by
    simpa only [Nat.cast_sum,Finset.sum_div] using tendsto_finsetSum Finset.univ (fun i _ => hd i)
  have hsmall : ∀ᶠ m : ℕ in atTop, ∀ i, a i ≠ 0 → (1/((m:ℝ)+1))*(∑ k, a k) < a i := by
    apply eventually_all.mpr
    intro i
    by_cases hi : a i = 0
    · simp [hi]
    have hh := tendsto_one_div_add_atTop_nhds_zero_nat.mul_const (∑ k, a k)
    rw [zero_mul] at hh
    exact (hh.eventually (gt_mem_nhds (hpos i hi))).mono fun _ h _ => h
  obtain ⟨m,hm⟩ := hsmall.exists
  let σ := 1/((m:ℝ)+1)
  refine ⟨σ,by dsimp [σ]; positivity,fun B => eventually_all.mpr fun i => ?_⟩
  by_cases hi : a i = 0
  · simp [hi]
  have hh : Tendsto (fun j => (d j i : ℝ)) atTop atTop := by
    apply ((hd i).pos_mul_atTop (hpos i hi) hNt).congr
    exact fun j => div_mul_cancel₀ _ (hN j).ne'
  filter_upwards [hh.eventually_gt_atTop (B:ℝ),((hd i).sub (hs.const_mul σ)).eventually
    (lt_mem_nhds (sub_pos.mpr (hm i hi)))] with j hj hx
  exact fun _ => ⟨by exact_mod_cast hj, (div_le_div_iff_of_pos_right (hN j)).mp (by
    rw [mul_div_assoc]; exact (sub_pos.mp hx).le)⟩

private theorem compact_radius (hK : IsCompact K) : ∃ M : ℕ, 1 ≤ M ∧ ∀ x ∈ K, ‖x‖ ≤ M := by
  obtain ⟨R,hr,hb⟩ := hK.isBounded.exists_pos_norm_le
  obtain ⟨M,hM⟩ := exists_nat_gt (R+1)
  refine ⟨M,?_ ,fun x hx => (hb x hx).trans (by linarith)⟩
  exact_mod_cast (show (1:ℝ) ≤ M by linarith)

set_option maxHeartbeats 1500000 in
theorem index_entropy_slack (hK : IsCompact K) (hμ : μ Kᶜ = 0) {α u : ℝ}
    (hI : HasInformationDimension μ α) (hu : 0 < u) (huα : u < α)
    {z : Rate (indexDAG S)} (hz : z ∈ RobustLimits (indexDAG S) μ) :
    scaleSource (indexDAG S) u z ∈ DiscreteVanishingLimits (indexDAG S) := by
  classical
  let G := indexDAG S
  obtain ⟨d,b,N,L,f,hN,hNt,hL,hE,hRate⟩ := hz
  have hd := tendsto_pi_nhds.mp hRate.fst_nhds
  have hb := tendsto_pi_nhds.mp hRate.snd_nhds
  obtain ⟨σ,hσ,hσd⟩ := active_widths hN hNt hd
  obtain ⟨M,hM,hMK⟩ := compact_radius hK
  let R : ℝ := (runGain G L 0 : ℝ)*M
  let L₀ : NNReal := ∑ v, L v
  obtain ⟨C,hC⟩ := exists_nat_gt (8*R*((L₀:ℝ)+1)+3)
  let a (n : ℕ) := ((2:ℝ)^n)⁻¹
  let m (n : ℕ) := (n+1)^2
  let t (n : ℕ) := a n/(2*((n:ℝ)+1)^2)
  let η (n : ℕ) := formatConverseMesh n L₀
  let P (n : ℕ) := (M+1)*2^n
  let τ (n : ℕ) : ℝ := 1/((n:ℝ)+1)
  let W (n : ℕ) := n+2*Nat.clog 2 (n+1)+Nat.clog 2 C
  have ha (n : ℕ) : 0 < a n := by dsimp [a]; positivity
  have ht (n : ℕ) : 0 < t n := by dsimp [t]; positivity
  have hη (n : ℕ) : 0 < η n := by dsimp [η,formatConverseMesh]; positivity
  have hτ (n : ℕ) : 0 < τ n := by dsimp [τ]; positivity
  have hm (n : ℕ) : (m n : ℝ) = ((n:ℝ)+1)^2 := by push_cast [m]; rfl
  have hshift (n : ℕ) : ∃ c ∈ Icc 0 (a n), μ {x | ¬FormatCellMargin c (a n) (t n) x} ≤
      ENNReal.ofReal ((τ n)^2) := by
    have hh : 2*t n ≤ a n/m n := by
      dsimp [t]; rw [hm]; apply le_of_eq; field_simp
    obtain ⟨i,hi⟩ := format_shift_exists μ (ha n) (show 0 < m n by dsimp [m]; positivity) hh
    let c := a n * i.val/m n
    refine ⟨c,⟨by dsimp [c]; positivity,?_⟩,?_⟩
    · apply (div_le_iff₀ (show (0:ℝ) < m n by rw [hm]; positivity)).mpr
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr i.isLt.le) (ha n).le
    · rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
      apply ENNReal.ofReal_le_ofReal
      change μ.real {x | ¬FormatCellMargin c (a n) (t n) x} ≤ _
      refine hi.trans_eq ?_
      rw [hm]; unfold τ; field_simp
  choose c hc hcB using hshift
  have hNtop : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hi : Tendsto (fun n : ℕ => gridEntropy μ ((2:ℝ)^n)/((n:ℝ)+1)) atTop (𝓝 α) := by
    have hh := hI.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2))
    simp only [Function.comp_def,Real.logb_pow,Real.logb_self_eq_one (by norm_num : (1:ℝ) < 2),mul_one] at hh
    have hratio : Tendsto (fun n : ℕ => (n:ℝ)/((n:ℝ)+1)) atTop (𝓝 1) := by
      have h := (hNtop.const_div_atTop 1).const_sub 1
      simp only [sub_zero] at h
      exact h.congr (fun n => by field_simp; ring)
    rw [← mul_one α]
    apply (hh.mul hratio).congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    field_simp
  let J : ℕ := Nat.clog 2 (2*(M+1)+2)
  let slack : ℝ := 6 + Real.log 2 + 2*((J:ℝ)+1)*Real.log 2
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hfitGrid : ∀ᶠ n : ℕ in atTop, u*((n:ℝ)+1)*Real.log 2 ≤
      entropy μ (formatFiniteShift (P n) (c n) (a n))-6-2*τ n*Real.log ((2*P n+1:ℕ)+1) := by
    have hi' := hi.sub (hNtop.const_div_atTop (slack/Real.log 2))
    rw [sub_zero] at hi'
    filter_upwards [hi'.eventually (lt_mem_nhds huα)] with n hn
    have hr (x : ℝ) (hx : x ∈ K) : dist x (c n) ≤ a n*P n := by
      have h := dist_triangle x 0 (c n)
      rw [dist_zero_right,dist_zero_left,Real.norm_of_nonneg (hc n).1] at h
      have ha₁ : a n ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
      have he : a n*(P n:ℝ) = (M:ℝ)+1 := by dsimp [a,P]; push_cast; field_simp
      rw [he]; linarith [hMK x hx,(hc n).2]
    have hE' := compact_shift_entropy hK hμ (ha n) hr
    simp only [a,inv_inv] at hE'
    have hA : ((2*P n+1:ℕ):ℝ)+1 ≤ (2:ℝ)^(n+J) := by
      have hJ := Nat.le_pow_clog (by decide : 1<2) (2*(M+1)+2)
      have hP : (2*P n+1)+1 ≤ 2^(n+J) := by
        unfold P
        rw [pow_add]
        calc
          _ ≤ 2^n*(2*(M+1)+2) := by
            have h₂ : 1 ≤ (2:ℕ)^n := Nat.succ_le_of_lt (pow_pos (by decide) _)
            nlinarith
          _ ≤ _ := Nat.mul_le_mul_left _ hJ
      exact_mod_cast hP
    have hpen : 2*τ n*Real.log ((2*P n+1:ℕ)+1) ≤ 2*((J:ℝ)+1)*Real.log 2 := by
      have hf := Real.log_le_log (show 0 < ((2*P n+1:ℕ):ℝ)+1 by positivity) hA
      rw [Real.log_pow, show ((n+J:ℕ):ℝ) = (n:ℝ)+J by simp] at hf
      refine (mul_le_mul_of_nonneg_left hf (show 0 ≤ 2*τ n by positivity)).trans ?_
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ hlog.le
      unfold τ
      have hn : (0:ℝ) ≤ n := Nat.cast_nonneg _
      rw [mul_one_div,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
      nlinarith [mul_nonneg hn (Nat.cast_nonneg (α := ℝ) J)]
    rw [← sub_div,lt_div_iff₀ (by positivity)] at hn
    have hn' := mul_le_mul_of_nonneg_right hn.le hlog.le
    rw [sub_mul,div_mul_cancel₀ _ hlog.ne'] at hn'
    unfold slack at hn'
    linarith
  obtain ⟨n₀,hn₀⟩ := eventually_atTop.mp hfitGrid
  let k (n : ℕ) := (ENNReal.ofReal ((t n/2)^2))⁻¹
  let A (n j : ℕ) (i : Fin s) := if z.1 i = 0 then 0 else ⌊(d j i : ℝ)*(u*((n:ℝ)+1))⌋₊
  have hex (n : ℕ) (hn : n₀ ≤ n) : ∃ j ≥ n,
      ∃ g : Discrete G (A n j) (fun _ => W n*b j 0) 2 2,
        ENNReal.ofReal (binaryBlockError G g) ≤
          (ENNReal.ofReal (τ n*σ))⁻¹*(2^s*(2*ENNReal.ofReal ((τ n)^2))) := by
    have hκ : k n ≠ ∞ := ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    have hsmall := ENNReal.Tendsto.const_mul (a := k n) hE (Or.inr hκ)
    rw [mul_zero] at hsmall
    have hB : 0 < ENNReal.ofReal ((τ n)^2) := ENNReal.ofReal_pos.mpr (by positivity)
    obtain ⟨j,hjn,hj,herr⟩ := ((eventually_ge_atTop n).and ((hσd (16*(2*P n+1))).and
      (hsmall.eventually (gt_mem_nhds hB)))).exists
    refine ⟨j,hjn,?_⟩
    have hpos (i : Fin s) (hh : A n j i ≠ 0) : z.1 i ≠ 0 := fun h => hh (by simp [A,h])
    have hfit (i : Fin s) : A n j i = 0 ∨ (0 < d j i ∧ 16*(2*P n+1) ≤ d j i ∧
        (A n j i : ℝ)*Real.log 2 ≤ d j i*(entropy μ (formatFiniteShift (P n) (c n) (a n))-
          6-2*τ n*Real.log ((2*P n+1:ℕ)+1))) := by
      by_cases hAi : A n j i = 0
      · exact Or.inl hAi
      have hj' := (hj i (hpos i hAi)).1
      refine Or.inr ⟨Nat.zero_lt_of_lt hj',hj'.le,?_⟩
      have hfloor : (A n j i : ℝ) ≤ d j i*(u*((n:ℝ)+1)) := by
        simp only [A,ite_eq_right (hpos i hAi)]; exact Nat.floor_le (by positivity)
      refine (mul_le_mul_of_nonneg_right hfloor hlog.le).trans ?_
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hn₀ n hn) (Nat.cast_nonneg _)
    have hgate (i : Fin s) : (L i.succ:ℝ)*η n ≤ t n/2 := by
      change (L i.succ:ℝ)*(t n/(2*((L₀:ℝ)+1))) ≤ t n/2
      rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by norm_num)]
      have hl : L i.succ ≤ L₀ := Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ _)
      have hl' : (L i.succ:ℝ) ≤ L₀ := by exact_mod_cast hl
      nlinarith only [mul_le_mul_of_nonneg_right hl' (ht n).le,ht n]
    have hwire : (2*⌈R/η n⌉₊+1)^b j 0 ≤ 2^(W n*b j 0) := by
      rw [pow_mul]
      exact Nat.pow_le_pow_left ((Nat.clog_le_iff_le_pow (by decide : 1<2)).mp
        (format_mesh_wire_bound (show 0 ≤ R by dsimp [R]; positivity) L₀ hC.le n)) _
    obtain ⟨g,hg⟩ := index_mesh_binary hK.measurableSet hμ (hτ n) hσ (ha n) (hη n) (ht n)
      (hL j) hgate hMK (show (runGain G L 0:ℝ)*(M:ℝ) ≤ R from le_rfl) hwire hfit
      (fun i hi => (hj i (hpos i hi)).2)
    refine ⟨g,hg.trans ?_⟩
    gcongr
    rw [two_mul]
    exact add_le_add (hcB n) herr.le
  let q (n : ℕ) := n+n₀
  have hq : Tendsto q atTop atTop := tendsto_add_atTop_nat n₀
  choose j hj g hg using fun n => hex (q n) (Nat.le_add_left _ _)
  have hjt : Tendsto j atTop atTop := tendsto_atTop_mono hj hq
  let D (n : ℕ) := (q n:ℝ)+1
  refine ⟨fun n => A (q n) (j n),fun n _ => W (q n)*b (j n) 0,fun n => D n*N (j n),g,
    fun n => mul_pos (by dsimp [D]; positivity) (hN _),?_,?_,?_⟩
  · apply ((hNtop.comp hq).atTop_mul_atTop₀ (hNt.comp hjt))
  · have heq (n : ℕ) : (ENNReal.ofReal (τ n*σ))⁻¹*(2^s*(2*ENNReal.ofReal ((τ n)^2))) =
        ENNReal.ofReal (2^s*2*(τ n/σ)) := by
      rw [ENNReal.ofReal_mul (hτ n).le,ENNReal.mul_inv (Or.inr ENNReal.ofReal_ne_top)
        (Or.inl ENNReal.ofReal_ne_top),pow_two,ENNReal.ofReal_mul (hτ n).le,
        ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 2),ENNReal.ofReal_ofNat,
        ENNReal.ofReal_div_of_pos hσ,div_eq_mul_inv]
      rw [show ((ENNReal.ofReal (τ n))⁻¹ * (ENNReal.ofReal σ)⁻¹) *
          (2^s*(2*(ENNReal.ofReal (τ n)*ENNReal.ofReal (τ n)))) =
          ((ENNReal.ofReal (τ n))⁻¹*ENNReal.ofReal (τ n)) *
            (2^s*2*(ENNReal.ofReal (τ n)*(ENNReal.ofReal σ)⁻¹)) by ac_rfl,
        ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (hτ n)).ne' ENNReal.ofReal_ne_top,one_mul]
    have htau : Tendsto τ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have hh := ((htau.div_const σ).const_mul ((2:ℝ)^s*2))
    simp only [zero_div,mul_zero] at hh
    have he := (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hh).comp hq
    simp only [ENNReal.ofReal_zero,Function.comp_def] at he
    have hvan := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he (fun _ => zero_le)
      (fun n => (heq (q n)) ▸ hg n)
    have hnon (n : ℕ) : 0 ≤ binaryBlockError G (g n) := by unfold binaryBlockError; positivity
    simpa only [Function.comp_def,ENNReal.toReal_ofReal (hnon _), ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hvan
  · apply Tendsto.prodMk_nhds
    · apply tendsto_pi_nhds.mpr
      intro i
      by_cases hi : z.1 i = 0
      · simp [A,hi]
      have hp : Tendsto (fun n => (d (j n) i:ℝ)*u/N (j n)) atTop (𝓝 (u*z.1 i)) := by
        apply (((hd i).comp hjt).const_mul u).congr
        intro n
        change u*((d (j n) i:ℝ)/N (j n)) = (d (j n) i:ℝ)*u/N (j n)
        ring
      have htop := (hNt.comp hjt).atTop_mul_atTop₀ (hNtop.comp hq)
      have hdiff : Tendsto (fun n => (A (q n) (j n) i:ℝ)/(D n*N (j n)) -
          (d (j n) i:ℝ)*u/N (j n)) atTop (𝓝 0) := by
        apply squeeze_zero_norm (fun n => ?_) (htop.const_div_atTop 1)
        have hdN : 0 < D n * N (j n) := mul_pos (by dsimp [D]; positivity) (hN _)
        change _ ≤ 1 / (N (j n)*D n)
        rw [mul_comm (N (j n))]
        have heq : (d (j n) i:ℝ)*u/N (j n) = (d (j n) i:ℝ)*(u*D n)/(D n*N (j n)) := by
          have hDn : D n ≠ 0 := ne_of_gt (by dsimp [D]; positivity)
          rw [← mul_assoc,mul_comm (D n) (N (j n)),mul_div_mul_right _ _ hDn]
        rw [heq,← sub_div,Real.norm_eq_abs,abs_div,abs_of_pos hdN]
        exact div_le_div_of_nonneg_right (by
          simp only [A,ite_eq_right hi,D]; exact Nat.abs_floor_sub_le (by positivity)) hdN.le
      simpa only [sub_add_cancel,zero_add] using hdiff.add hp
    · apply tendsto_pi_nhds.mpr
      intro v
      have hv : v.val = 0 := by
        have hd := v.property
        cases hw : v.val using Fin.cases with
        | zero => rfl
        | succ i => rw [hw] at hd; cases hd
      have hh := ((format_mesh_overhead_negligible C).comp hq).mul ((hb v).comp hjt)
      apply (by simpa only [one_mul] using hh : Tendsto _ atTop (𝓝 (z.2 v))).congr
      intro n
      simp only [normalized,Function.comp_def,W,D,Nat.cast_mul,mul_div_mul_comm,← hv]

theorem index_entropy_region (hK : IsCompact K) (hμ : μ Kᶜ = 0) {α : ℝ}
    (hα : 0 < α) (hI : HasInformationDimension μ α) :
    RobustRegion (indexDAG S) μ ⊆ (scaleSource (indexDAG S) α) ⁻¹' DiscreteVanishingRegion (indexDAG S) := by
  let G := indexDAG S
  have hc : IsClosed (DiscreteVanishingRegion G) := isClosed_closure
  apply closure_minimal _ (hc.preimage (continuous_scaleSource G α))
  intro z hz
  have h : MapsTo (fun u : ℝ => scaleSource G u z) (Ioo 0 α) (DiscreteVanishingLimits G) :=
    fun _ hu => index_entropy_slack hK hμ hI hu.1 hu.2 hz
  have hmem : α ∈ closure (Ioo 0 α) := by
    rw [closure_Ioo hα.ne]
    exact ⟨hα.le,le_rfl⟩
  exact h.closure (continuous_scaleSource_parameter G z) hmem

#print axioms Network.Source.index_entropy_region
end Network.Source
