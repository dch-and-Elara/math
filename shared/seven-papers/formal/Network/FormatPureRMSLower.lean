import Network.FormatPureRMSMesh
import Network.FormatConverseMesh
import Network.ChunkLimits

namespace Network

open Set Filter MeasureTheory
open scoped _root_.Topology NNReal ENNReal

variable {s n : ℕ} {G : Topology s n}

private theorem format_active_source_shares {N : ℕ → ℝ} {D : ℕ → Fin s → ℕ} {z : Fin s → ℝ}
    (hN : ∀ j, 0 < N j) (ht : Tendsto N atTop atTop)
    (hd : ∀ i, Tendsto (fun j => (D j i:ℝ)/N j) atTop (𝓝 (z i))) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ A : ℕ, ∀ᶠ j in atTop, ∀ i, z i ≠ 0 →
      A < D j i ∧ τ*(∑ a, D j a : ℕ) ≤ D j i := by
  have hz (i : Fin s) (hi : z i ≠ 0) : 0 < z i :=
    lt_of_le_of_ne (ge_of_tendsto (hd i) (Eventually.of_forall fun j =>
      div_nonneg (Nat.cast_nonneg _) (hN j).le)) (Ne.symm hi)
  have hs : Tendsto (fun j => (↑(∑ a, D j a : ℕ):ℝ)/N j) atTop (𝓝 (∑ a, z a)) := by
    simpa only [Nat.cast_sum,Finset.sum_div] using tendsto_finsetSum Finset.univ (fun i _ => hd i)
  have hsmall : ∀ᶠ b : ℕ in atTop, ∀ i, z i ≠ 0 → 1/((b:ℝ)+1)*(∑ a, z a) < z i := by
    apply eventually_all.mpr
    intro i
    by_cases hi : z i = 0
    · simp [hi]
    have h := tendsto_one_div_add_atTop_nhds_zero_nat.mul_const (∑ a, z a)
    rw [zero_mul] at h
    exact (h.eventually (gt_mem_nhds (hz i hi))).mono fun _ h _ => h
  obtain ⟨b,hb⟩ := hsmall.exists
  let τ := 1/((b:ℝ)+1)
  refine ⟨τ,by dsimp [τ]; positivity,fun A => eventually_all.mpr fun i => ?_⟩
  by_cases hi : z i = 0
  · simp [hi]
  have htop : Tendsto (fun j => (D j i:ℝ)) atTop atTop := by
    apply ((hd i).pos_mul_atTop (hz i hi) ht).congr
    exact fun j => div_mul_cancel₀ _ (hN j).ne'
  have hh := ((hd i).sub (hs.const_mul τ)).eventually (lt_mem_nhds (sub_pos.mpr (hb i hi)))
  filter_upwards [htop.eventually_gt_atTop (A:ℝ),hh] with j h₁ h₂
  refine fun _ => ⟨by exact_mod_cast h₁,?_⟩
  apply (div_le_div_iff_of_pos_right (hN j)).mp
  rw [mul_div_assoc]
  exact (sub_pos.mp h₂).le

private noncomputable def formatOuterWidth (γ z : ℝ) (d : ℕ) : ℕ :=
  if z = 0 then 0 else ⌊(d:ℝ)*γ⌋₊

private theorem format_outer_width_limit {N : ℕ → ℝ} {d : ℕ → ℕ} {u k z : ℝ}
    (hu : 0 < u) (hk : 0 < k) (hN : ∀ j, 0 < N j) (ht : Tendsto N atTop atTop)
    (hd : Tendsto (fun j => (d j:ℝ)/N j) atTop (𝓝 z)) :
    Tendsto (fun j => (formatOuterWidth (u*k) z (d j):ℝ)/(k*N j)) atTop (𝓝 (u*z)) := by
  by_cases h : z = 0
  · simp [formatOuterWidth,h]
  have hh := scaled_slot_tendsto (y := fun j => (formatOuterWidth (u*k) z (d j):ℝ))
    (x := fun j => (d j:ℝ)) (inv_pos.mpr hk) (inv_pos.mpr hu) hN ht hd
  simp only [inv_inv,← mul_inv,div_inv_eq_mul] at hh
  rw [show (fun j => (formatOuterWidth (u*k) z (d j):ℝ)/(k*N j)) =
      fun j => (formatOuterWidth (u*k) z (d j):ℝ)/(N j*k) by funext j; rw [mul_comm k]]
  apply hh
  intro j
  simp only [formatOuterWidth,ite_eq_right h]
  exact Nat.abs_floor_sub_le (by positivity)

private theorem format_high_dyadic_entropy {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Icc (0:ℝ) 1)ᶜ = 0) {v : ℝ} (hv : v < formatPrefixUpperDimension μ 2) :
    ∃ᶠ m : ℕ in atTop, v < formatPrefixEntropy μ 2 m / m := by
  by_contra! h
  let f (m : ℕ) := formatPrefixEntropy μ 2 m / (m:ℝ)
  have hnon (m : ℕ) : 0 ≤ f m := div_nonneg (formatPrefixEntropy_dyadic_bounds μ hμ m).1 (Nat.cast_nonneg _)
  have hbd (m : ℕ) : f m ≤ 1 := by
    by_cases hm : m = 0
    · simp [f,hm]
    · exact (div_le_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm))).mpr (by
        simpa using (formatPrefixEntropy_dyadic_bounds μ hμ m).2)
  have he : limsup f atTop ≤ v :=
    (limsup_le_iff' (isCoboundedUnder_le_of_le _ hnon) (isBoundedUnder_of ⟨1,hbd⟩)).mpr
      (fun y hy => h.mono fun _ hx => hx.trans hy.le)
  exact hv.not_ge (by simpa only [formatPrefixUpperDimension,Nat.cast_ofNat,
    Real.logb_self_eq_one (by norm_num : (1:ℝ)<2),mul_one,f] using he)

private theorem format_discrete_from_approx {z : Rate G}
    (h : ∀ ε > (0:ℝ), ∀ T : ℝ, ∃ (d : Fin s → ℕ) (b : Fin n → ℕ) (N : ℝ)
        (f : Discrete G d b 2 2), 0 < N ∧ T ≤ N ∧
        binaryBlockError G f ≤ ε ∧ dist (normalized G d b N) z ≤ ε) :
    z ∈ DiscreteVanishingLimits G := by
  choose d b N f hN hT he hz using fun j : ℕ => h (1/((j:ℝ)+1)) (by positivity) j
  have hε : Tendsto (fun j : ℕ => 1/((j:ℝ)+1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨d,b,N,f,hN,tendsto_atTop_mono hT tendsto_natCast_atTop_atTop,?_,?_⟩
  · exact squeeze_zero (fun _ => by unfold binaryBlockError; positivity) he hε
  · exact tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg) hz hε)

/-- Choose both resolutions along a diagonal. Spatial block length first
    makes the MSE term negligible at the selected scalar resolution. The
    vanishing boundary budget is paid by increasing that resolution. -/
theorem format_pure_dyadic_converse_slack {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Icc (0:ℝ) 1)ᶜ = 0) (P : FormatPureSources G) {u : ℝ}
    (hu : 0 < u) (hu' : u < formatPrefixUpperDimension μ 2) {z : Rate G}
    (hz : z ∈ FormatPureRMSLimits P μ) : scaleSource G u z ∈ DiscreteVanishingLimits G := by
  obtain ⟨d,b,N,R,L,f,hR,hN,ht,hf,herr,hrate⟩ := hz
  let M : ℝ := 1+∑ v, 2*(L v:ℝ)
  have hM : 1 ≤ M := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => by positivity)
  have hLM (v : Fin n) : 2*(L v:ℝ) ≤ M :=
    (Finset.single_le_sum (f := fun v => 2*(L v:ℝ)) (fun _ _ => by positivity)
      (Finset.mem_univ v)).trans (le_add_of_nonneg_left zero_le_one)
  let Z := Real.toNNReal (M^n)
  have hZ : (Z:ℝ) = M^n := Real.coe_toNNReal _ (by positivity : 0 ≤ M^n)
  let R' := M^n*(2*R+1)
  have hR' : 0 ≤ R' := by dsimp [R']; positivity
  obtain ⟨C,hC⟩ := exists_nat_gt (8*R'*((Z:ℝ)+1)+3)
  let W (m : ℕ) := m+2*Nat.clog 2 (m+1)+Nat.clog 2 C
  let K : ℝ := 5+6/Real.log 2
  have hK : 0 ≤ K := by dsimp [K]; positivity
  obtain ⟨τ,hτ,hshares⟩ := format_active_source_shares hN ht (tendsto_pi_nhds.mp hrate.fst_nhds)
  apply format_discrete_from_approx
  intro ε hε T
  obtain ⟨v, huv, hv⟩ := exists_between hu'
  have hW : Tendsto (fun m : ℕ => (W m:ℝ)/(m:ℝ)) atTop (𝓝 1) := by
    have hN₀ : Tendsto (fun m : ℕ => (m:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    have h := (format_mesh_overhead_negligible C).mul ((hN₀.const_div_atTop 1).const_add 1)
    simp only [add_zero,mul_one] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with m hm
    have hm₀ : (0:ℝ) < m := by exact_mod_cast hm
    change (W m:ℝ)/((m:ℝ)+1)*(1+1/(m:ℝ)) = _
    field_simp
  have hN₀ : Tendsto (fun m : ℕ => (m:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hb : ∀ᶠ m : ℕ in atTop, u*((W m:ℝ)/m)+K/m < v := by
    have h := (hW.const_mul u).add (hN₀.const_div_atTop K)
    simp only [mul_one,add_zero] at h
    exact h.eventually (gt_mem_nhds huv)
  have hbdy : ∀ᶠ m : ℕ in atTop, (2:ℝ)^s*n/(τ*((m:ℝ)+1)) < ε/2 := by
    have ht := ((tendsto_atTop_mono (fun m : ℕ => le_add_of_nonneg_right zero_le_one) hN₀).const_mul_atTop hτ)
    exact (ht.const_div_atTop ((2:ℝ)^s*n)).eventually (gt_mem_nhds (by positivity))
  obtain ⟨m,⟨⟨hm,hmB⟩,hmE⟩,hmH⟩ := (((eventually_gt_atTop (0:ℕ)).and hbdy).and hb).and_frequently
    (format_high_dyadic_entropy hμ hv) |>.exists
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have hW' : 0 < (W m:ℝ) := by
    change 0 < ((m+2*Nat.clog 2 (m+1)+Nat.clog 2 C : ℕ):ℝ)
    positivity
  have hentropy : u*(W m:ℝ)+K < formatPrefixEntropy μ 2 m := by
    have hh := (lt_div_iff₀ hm').mp hmH
    have hb := mul_lt_mul_of_pos_right hmE hm'
    rw [add_mul,mul_assoc,div_mul_cancel₀ _ hm'.ne',div_mul_cancel₀ _ hm'.ne'] at hb
    exact hb.trans hh
  let p := (2:ℝ)^m
  let a := p⁻¹
  let q := (m+1)^2
  let r := 1/((m:ℝ)+1)
  let t := a/(2*((m:ℝ)+1)^2)
  let η := formatConverseMesh m Z
  have ha : 0 < a := by dsimp [a,p]; positivity
  have hr : 0 < r := by dsimp [r]; positivity
  have ht' : 0 < t := by positivity
  have hq : 0 < q := by dsimp [q]; positivity
  have hη : 0 < η := by dsimp [η,formatConverseMesh]; positivity
  have hg : M^n*η ≤ t/2 := by
    change M^n*(t/(2*((Z:ℝ)+1))) ≤ t/2
    rw [← hZ,← mul_div_assoc]
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith only [ht']
  have hη1 : η ≤ 1 := by
    have hp : 1 ≤ p := by dsimp [p]; exact one_le_pow₀ (by norm_num)
    have hx : a ≤ 1 := inv_le_one_of_one_le₀ hp
    have hy : t ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by nlinarith [show 0 ≤ (m:ℝ) by positivity, hx])
    exact (div_le_iff₀ (by positivity : 0 < 2*((Z:ℝ)+1))).mpr (by linarith [Z.coe_nonneg,hy])
  have hmargin : 2*t ≤ a/q := by dsimp [t,q]; push_cast; field_simp; exact le_rfl
  obtain ⟨j,hj⟩ := format_shift_exists μ ha hq hmargin
  let c := a*j.val/q
  have hc : c ∈ Icc 0 a := ⟨by dsimp [c]; positivity,
    (div_le_iff₀ (by exact_mod_cast hq : (0:ℝ)<q)).mpr
      (mul_le_mul_of_nonneg_left (by exact_mod_cast j.isLt.le) ha.le)⟩
  have hlog := Real.log_pos (by norm_num : (1:ℝ)<2)
  have hH := format_shifted_entropy_lower μ hμ m hc
  have hpen : (2*r)*Real.log (((2*2^m+1:ℕ):ℝ)+1) ≤ 4*Real.log 2 := by
    have hh : (((2*2^m+1:ℕ):ℝ)+1) ≤ (2:ℝ)^(m+2) := by
      push_cast
      rw [pow_add]
      have hp : 1 ≤ (2:ℝ)^m := one_le_pow₀ (by norm_num)
      norm_num
      linarith
    have hh' : Real.log (((2*2^m+1:ℕ):ℝ)+1) ≤ ((m:ℝ)+2)*Real.log 2 := by
      simpa only [Real.log_pow,Nat.cast_add,Nat.cast_ofNat] using Real.log_le_log (by positivity) hh
    apply (mul_le_mul_of_nonneg_left hh' (by positivity : 0 ≤ 2*r)).trans
    dsimp [r]
    rw [show 2*(1/((m:ℝ)+1))*(((m:ℝ)+2)*Real.log 2) =
      (2*((m:ℝ)+2)/((m:ℝ)+1))*Real.log 2 by ring]
    apply mul_le_mul_of_nonneg_right _ hlog.le
    exact (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hbits : u*W m*Real.log 2 ≤ shannon (atomMass μ (formatFiniteShift (2^m) c a)) -
      6 - (2*r)*Real.log (((2*2^m+1:ℕ):ℝ)+1) := by
    have h₁ := mul_le_mul_of_nonneg_right hentropy.le hlog.le
    have h₂ := (le_div_iff₀ hlog).mp (show formatPrefixEntropy μ 2 m-1 ≤
      shannon (atomMass μ (formatFiniteShift (2^m) c a))/Real.log 2 from
        sub_le_iff_le_add.mpr (by simpa only [shannonBits] using hH))
    dsimp [K] at h₁
    rw [add_mul,add_mul,div_mul_cancel₀ _ hlog.ne'] at h₁
    linarith only [h₁,h₂,hpen]
  let A (j : ℕ) (i : Fin s) := formatOuterWidth (u*W m) (z.1 i) (d j i)
  let bw (j : ℕ) (v : Fin n) := W m*b j v
  have hrd : Tendsto (fun j => normalized G (A j) (bw j) ((W m:ℝ)*N j)) atTop (𝓝 (scaleSource G u z)) := by
    apply Tendsto.prodMk_nhds
    · apply tendsto_pi_nhds.mpr
      intro i
      exact format_outer_width_limit hu hW' hN ht ((tendsto_pi_nhds.mp hrate.fst_nhds) i)
    · apply tendsto_pi_nhds.mpr
      intro v
      apply ((tendsto_pi_nhds.mp hrate.snd_nhds) v).congr
      intro j
      simp only [bw,normalized,Nat.cast_mul]
      exact (mul_div_mul_left _ _ hW'.ne').symm
  let U := (ENNReal.ofReal (τ*r))⁻¹*2^s
  let V := (ENNReal.ofReal ((t/2)^2))⁻¹
  have hU : U ≠ ∞ := by dsimp [U]; finiteness
  have hV : V ≠ ∞ := ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hsmall : ∀ᶠ j : ℕ in atTop, U*(V*normalizedMSE G μ (f j)) < ENNReal.ofReal (ε/2) := by
    have h₁ := ENNReal.Tendsto.const_mul (a := V) herr (Or.inr hV)
    rw [mul_zero] at h₁
    have h₂ := ENNReal.Tendsto.const_mul (a := U) h₁ (Or.inr hU)
    rw [mul_zero] at h₂
    exact h₂.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr (by positivity)))
  obtain ⟨l,⟨⟨hl,hlT⟩,hlr⟩,hls⟩ := (((hshares (16*(2*2^m+1))).and
    ((ht.const_mul_atTop hW').eventually_ge_atTop T)).and
      (hrd.eventually (Metric.ball_mem_nhds _ hε))).and hsmall |>.exists
  have hsize (i : Fin s) (hi : A l i ≠ 0) : 0 < d l i ∧ 16*(2*2^m+1) ≤ d l i ∧
      τ*(∑ j, d l j : ℕ) ≤ d l i := by
    have hz' : z.1 i ≠ 0 := fun h => hi (by simp [A,formatOuterWidth,h])
    exact ⟨Nat.zero_lt_of_lt (hl i hz').1,(hl i hz').1.le,(hl i hz').2⟩
  have hfit (i : Fin s) (hi : A l i ≠ 0) : (A l i:ℝ)*Real.log 2 ≤ d l i *
      (shannon (atomMass μ (formatFiniteShift (2^m) c a)) - 6 - (2*r)*Real.log (((2*2^m+1:ℕ):ℝ)+1)) := by
    have hz' : z.1 i ≠ 0 := fun h => hi (by simp [A,formatOuterWidth,h])
    have hfloor : (A l i:ℝ) ≤ (d l i:ℝ)*(u*W m) := by
      simp only [A,formatOuterWidth,ite_eq_right hz']
      exact Nat.floor_le (by positivity)
    apply (mul_le_mul_of_nonneg_right hfloor hlog.le).trans
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hbits (Nat.cast_nonneg _)
  have hw (v : Fin n) (_ : G.demand v = none) :
      (2*⌈M^n*(2*R+η)/η⌉₊+1)^b l v ≤ 2^bw l v := by
    have hle : M^n*(2*R+η)/η ≤ R'/η := by
      apply div_le_div_of_nonneg_right _ hη.le
      exact mul_le_mul_of_nonneg_left (add_le_add_right hη1 _) (by positivity)
    have hh := Nat.clog_mono_right 2
      (show 2*⌈M^n*(2*R+η)/η⌉₊+1 ≤ 2*⌈R'/η⌉₊+1 from by gcongr)
    exact Nat.pow_le_pow_left ((Nat.clog_le_iff_le_pow (by decide)).mp
      (hh.trans (format_mesh_wire_bound hR' Z hC.le m))) _ |>.trans_eq (pow_mul ..).symm
  obtain ⟨g,hg⟩ := format_pure_quantized_outer hμ P (f l) hR (hf l) hM hLM hη ha ht' hg hr hτ
    hsize hfit hw
  have hbdy' : U*((n:ℝ≥0∞)*μ {x | ¬ FormatCellMargin c a t x}) ≤ ENNReal.ofReal (ε/2) := by
    have hh : μ {x | ¬ FormatCellMargin c a t x} ≤ ENNReal.ofReal (1/(q:ℝ)) :=
      (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by positivity)).mpr hj
    apply (mul_le_mul_right (mul_le_mul_right hh _) _).trans
    have he : U*((n:ℝ≥0∞)*ENNReal.ofReal (1/(q:ℝ))) = ENNReal.ofReal ((2:ℝ)^s*n/(τ*((m:ℝ)+1))) := by
      dsimp [U]
      rw [← ENNReal.ofReal_inv_of_pos (mul_pos hτ hr),← ENNReal.ofReal_ofNat,← ENNReal.ofReal_pow (by norm_num : (0:ℝ)≤2),
        ← ENNReal.ofReal_natCast n,← ENNReal.ofReal_mul (Nat.cast_nonneg _),
        ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
      congr 1
      dsimp [r,q]
      push_cast
      field_simp
    rw [he]
    exact ENNReal.ofReal_le_ofReal hmB.le
  have herr' : ENNReal.ofReal (binaryBlockError G g) ≤ ENNReal.ofReal ε := by
    rw [← mul_assoc,mul_add] at hg
    exact hg.trans ((add_le_add hbdy' hls.le).trans_eq (by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring))
  exact ⟨A l,bw l,(W m:ℝ)*N l,g,mul_pos hW' (hN l),hlT,
    (ENNReal.ofReal_le_ofReal_iff hε.le).mp herr',hlr.le⟩

#print axioms Network.format_pure_dyadic_converse_slack

end Network
