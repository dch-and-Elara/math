import Network.SourceDyadicChildren
import Network.SourceContextQuantile
import Network.SourceContextRegion

namespace Network.Source
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal _root_.Topology

variable {K : Set ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]

private theorem same_label_entropy {I J : Type} [Fintype I] [Fintype J]
    [MeasurableSpace I] [MeasurableSpace J] [MeasurableSingletonClass I] [MeasurableSingletonClass J]
    {f : ℝ → I} {g : ℝ → J} (hf : Measurable f) (hg : Measurable g) (hμ : μ Kᶜ = 0)
    (he : ∀ x ∈ K, ∀ y ∈ K, f x = f y ↔ g x = g y) : entropy μ f = entropy μ g := by
  classical
  let F (i : I) := if h : ∃ x ∈ K, f x = i then g h.choose else g 0
  let G (j : J) := if h : ∃ x ∈ K, g x = j then f h.choose else f 0
  have hae : ∀ᵐ x ∂μ, x ∈ K := mem_ae_iff.mpr hμ
  have hF : ∀ᵐ x ∂μ, F (f x) = g x := hae.mono fun x hx => by
    have hu : ∃ y ∈ K, f y = f x := ⟨x,hx,rfl⟩
    exact (dite_eq_left hu).trans ((he _ hu.choose_spec.1 _ hx).mp hu.choose_spec.2)
  have hG : ∀ᵐ x ∂μ, G (g x) = f x := hae.mono fun x hx => by
    have hu : ∃ y ∈ K, g y = g x := ⟨x,hx,rfl⟩
    exact (dite_eq_left hu).trans ((he _ hu.choose_spec.1 _ hx).mpr hu.choose_spec.2)
  exact le_antisymm (entropy_map hg G hG) (entropy_map hf F hF)

private theorem dyadic_joint_entropy {I : Type} [Fintype I] [MeasurableSpace I]
    [MeasurableSingletonClass I] (hK : IsCompact K) (hμ : μ Kᶜ = 0)
    (n m : ℕ) {p : ℝ → I} (hp : Measurable p) (c : I ↪ ℤ)
    (hc : ∀ x ∈ K, c (p x) = ⌊(2:ℝ)^n*x⌋) :
    let q (i : I) (x : ℝ) := (2:ℝ)^n*x - c i
    gridEntropy μ ((2:ℝ)^(n+m)) * Real.log 2 =
      entropy μ (fun x => (p x, childLabel (2^m) (q (p x) x))) := by
  classical
  intro q
  let M : ℕ := 2^m
  let _ : NeZero M := ⟨by unfold M; positivity⟩
  let F (x : ℝ) := (p x,childLabel M (q (p x) x))
  have hq : Measurable fun x => q (p x) x := ((measurable_id.const_mul ((2:ℝ)^n))).sub
    ((measurable_of_finite (fun i => (c i : ℝ))).comp hp)
  have hF : Measurable F := hp.prodMk ((childLabel_measurable M).comp hq)
  obtain ⟨J,g,hg,hval,he⟩ := grid_model hK hμ (t := (2:ℝ)^(n+m)) (by positivity)
  have hfloor (x : ℝ) (hx : x ∈ K) :
      (g x).val = (M:ℤ)*c (p x)+(F x).2.val := by
    have hq' : q (p x) x ∈ Ico (0:ℝ) 1 := by
      dsimp [q]; rw [hc x hx]; exact ⟨sub_nonneg.mpr (Int.floor_le _),by linarith [Int.lt_floor_add_one ((2:ℝ)^n*x)]⟩
    rw [hval x hx]
    have h₁ := childLabel_floor (M := M) hq'
    have h₂ : (2:ℝ)^(n+m)*x = (M:ℝ)*q (p x) x + ((M:ℤ)*c (p x) : ℤ) := by
      dsimp [M,q]; push_cast; rw [pow_add]; ring
    rw [h₂,Int.floor_add_intCast,← h₁]
    exact add_comm _ _
  rw [he,div_mul_cancel₀ _ (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne']
  apply same_label_entropy hg hF hμ
  intro x hx y hy
  constructor
  · intro h
    have hh := congrArg Subtype.val h
    rw [hfloor x hx,hfloor y hy] at hh
    have hM : (0:ℤ) < M := by exact_mod_cast NeZero.pos M
    have hlt (z : ℝ) : ((F z).2.val:ℤ) < M := by exact_mod_cast (F z).2.isLt
    have hnon (z : ℝ) : (0:ℤ) ≤ (F z).2.val := by positivity
    have hp' : c (p x) = c (p y) := by
      rcases lt_trichotomy (c (p x)) (c (p y)) with h | h | h
      · have h' := mul_le_mul_of_nonneg_left (show c (p x)+1 ≤ c (p y) by omega) hM.le
        rw [mul_add,mul_one] at h'; exfalso; linarith [hlt x,hnon y]
      · exact h
      · have h' := mul_le_mul_of_nonneg_left (show c (p y)+1 ≤ c (p x) by omega) hM.le
        rw [mul_add,mul_one] at h'; exfalso; linarith [hlt y,hnon x]
    refine Prod.ext (c.injective hp') (Fin.ext ?_)
    rw [hp'] at hh
    exact_mod_cast add_left_cancel hh
  · intro h
    apply Subtype.ext
    rw [hfloor x hx,hfloor y hy]
    have h₁ : p x = p y := congrArg Prod.fst h
    rw [h₁,congrArg Prod.snd h]

/-- Pinsker's inequality for a finite probability vector and the uniform vector,
    with natural-logarithm divergence and the full L¹ distance. -/
def FinitePinsker : Prop := ∀ (M : ℕ) (_ : 0 < M) (p : Fin M → ℝ),
  (∀ j, 0 ≤ p j) → (∑ j, p j = 1) →
    childDeviation p ^ 2 ≤ 2*(∑ j, p j*Real.log (p j/(M:ℝ)⁻¹))

theorem uniform_kl_eq_deficit {M : ℕ} (hM : 0 < M) (p : Fin M → ℝ)
    (hp : ∀ j, 0 ≤ p j) (hs : ∑ j, p j = 1) :
    (∑ j, p j*Real.log (p j/(M:ℝ)⁻¹)) = Real.log M-shannon p := by
  have hM' : (0:ℝ) < M := Nat.cast_pos.mpr hM
  have he (j : Fin M) : p j*Real.log (p j/(M:ℝ)⁻¹) = p j*Real.log M-Real.negMulLog (p j) := by
    rcases eq_or_lt_of_le (hp j) with h | h
    · simp [← h]
    · rw [Real.log_div h.ne' (inv_ne_zero hM'.ne'),Real.log_inv,Real.negMulLog_eq_neg]
      ring
  simp_rw [he]
  rw [Finset.sum_sub_distrib,← Finset.sum_mul,hs,one_mul,shannon]

set_option maxHeartbeats 1000000 in
theorem dyadic_context (hK : IsCompact K) (hμ : μ Kᶜ = 0) (hP : FinitePinsker)
    (n m : ℕ) {δ : ℝ} (hδ : 0 < δ)
    (he : ((m:ℝ)-dyadicWindowEntropy μ n m)*Real.log 2 ≤ δ^3/2) :
    ∃ (J : Finset ℤ) (ρ : Measure ↥J) (_ : IsProbabilityMeasure ρ)
      (C : ContextZoom (ρ.prod (intervalUniform 0 1)) (intervalUniform 0 1) μ
        (((2:ℝ)^n)⁻¹) (δ+((2:ℝ)^m)⁻¹)),
      (ρ.prod (intervalUniform 0 1)) C.goodᶜ ≤ ENNReal.ofReal δ := by
  classical
  obtain ⟨J,p,hp,hval,hh⟩ := grid_model hK hμ (t := (2:ℝ)^n) (by positivity)
  let I := ↥J
  let ρ := μ.map p
  let _ : IsProbabilityMeasure ρ := ⟨by simp [ρ,Measure.map_apply hp MeasurableSet.univ]⟩
  let M : ℕ := 2^m
  let _ : NeZero M := ⟨by dsimp [M]; positivity⟩
  let r := ((2:ℝ)^n)⁻¹
  let a (i : I) := r*(i.val:ℝ)
  let q (i : I) (x : ℝ) := (2:ℝ)^n*x-(i.val:ℝ)
  let ν := conditionalMap μ p q
  let l := childLabel M
  have hq (i : I) : Measurable (q i) := (measurable_id.const_mul ((2:ℝ)^n)).sub_const i.val
  let _ (i : I) : IsProbabilityMeasure (ν i) := conditionalMap_probability hq i
  have hae : ∀ᵐ x ∂μ, x ∈ K := mem_ae_iff.mpr hμ
  have hq' : ∀ᵐ x ∂μ, q (p x) x ∈ Ico (0:ℝ) 1 := hae.mono fun x hx => by
    dsimp [q]; rw [hval x hx]
    exact ⟨sub_nonneg.mpr (Int.floor_le _),by linarith [Int.lt_floor_add_one ((2:ℝ)^n*x)]⟩
  have hs (i : I) : ν i (Ico (0:ℝ) 1)ᶜ = 0 := conditionalMap_supported hq measurableSet_Ico (by simp) hq' i
  have hIcc (i : I) : ν i (Icc (0:ℝ) 1)ᶜ = 0 := measure_mono_null (compl_subset_compl.mpr Ico_subset_Icc_self) (hs i)
  let P (i : I) := atomMass μ p i
  let Q (i : I) := atomMass (ν i) l
  let D (i : I) := Real.log (M:ℝ)-shannon (Q i)
  have hQ (i : I) : ∑ j, Q i j = 1 := atomMass_sum _ (childLabel_measurable M)
  have hD (i : I) : 0 ≤ D i := sub_nonneg.mpr (by simpa [entropy,Q,l,Fintype.card_fin] using
    (entropy_bound (μ := ν i) (childLabel_measurable M)))
  have hsum : ∑ i, P i * D i = ((m:ℝ)-dyadicWindowEntropy μ n m)*Real.log 2 := by
    let F (x : ℝ) := (p x,l (q (p x) x))
    have hE := dyadic_joint_entropy hK hμ n m hp ⟨Subtype.val,Subtype.val_injective⟩ hval
    change gridEntropy μ ((2:ℝ)^(n+m))*Real.log 2 = entropy μ F at hE
    have hat (i : I) (j : Fin M) : atomMass μ F (i,j) = P i*Q i j :=
      (conditionalMap_atom hq (childLabel_measurable M) i j).symm
    have hchain : entropy μ F = entropy μ p + ∑ i, P i*shannon (Q i) := by
      unfold entropy shannon
      rw [Fintype.sum_prod_type]
      simp_rw [hat, Real.negMulLog_mul, Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul,hQ,one_mul]
      rfl
    unfold dyadicWindowEntropy
    rw [sub_mul,sub_mul,hh,div_mul_cancel₀ _ (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne',hE,hchain]
    simp only [D, mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,P,M,
      Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
    rw [atomMass_sum μ hp,one_mul,add_sub_cancel_left]
  let good : Set I := {i | childDeviation (Q i) ≤ δ}
  have hbad : ρ goodᶜ ≤ ENNReal.ofReal δ := by
    let B := Finset.univ.filter fun i : I => i ∉ good
    have hB : ↑B = goodᶜ := by ext i; simp [B]
    have hmass : (ρ goodᶜ).toReal = ∑ i ∈ B, P i := by
      rw [← hB,← sum_measure_singleton,ENNReal.toReal_sum (by intros; exact measure_ne_top _ _)]
      exact Finset.sum_congr rfl fun i _ => by rw [show ρ {i} = μ (p ⁻¹' {i}) from Measure.map_apply hp (measurableSet_singleton _)]; rfl
    have hbound : δ^2 * (ρ goodᶜ).toReal ≤ δ^3 := by
      rw [hmass,Finset.mul_sum]
      calc
        _ ≤ ∑ i ∈ B, 2*(P i*D i) := by
          apply Finset.sum_le_sum
          intro i hi
          have hd : δ < childDeviation (Q i) := lt_of_not_ge (Finset.mem_filter.mp hi).2
          have hpin := hP M (NeZero.pos _) (Q i) (atomMass_nonneg _ _) (hQ i)
          rw [uniform_kl_eq_deficit (NeZero.pos M) _ (atomMass_nonneg _ _) (hQ i)] at hpin
          have hx := mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ hδ.le hd.le 2).trans hpin) (atomMass_nonneg μ p i)
          simpa only [D,mul_left_comm, mul_comm,mul_assoc] using hx
        _ ≤ ∑ i, 2*(P i*D i) := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun i _ _ => mul_nonneg (by norm_num) (mul_nonneg (atomMass_nonneg μ p i) (hD i)))
        _ ≤ _ := by rw [← Finset.mul_sum,hsum]; linarith
    rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
    apply ENNReal.ofReal_le_ofReal
    apply le_of_mul_le_mul_left _ (by positivity : 0 < δ^2)
    nlinarith only [hbound]
  obtain ⟨C,hC⟩ := context_quantile (ρ := ρ) hIcc a (show 0 < r by dsimp [r]; positivity)
      (show 0 ≤ δ+((2:ℝ)^m)⁻¹ by positivity) good (fun i hi t ht =>
        (child_cdf_bound (M := M) (hs i) ht).trans (by push_cast [M]; exact add_le_add hi le_rfl))
      (fun A hA => conditionalMap_mixture hp hq (fun i => measurable_const.add (measurable_id.const_mul r))
        (Eventually.of_forall fun x => by dsimp [r,a,q]; field_simp; ring) hA)
  exact ⟨J,ρ,inferInstance,C,hC.trans_le hbad⟩

/-- The dyadic entropy-window criterion of §6.3, on the original robust region
    and with the original source and wire rate coordinates. -/
theorem dyadic_entropy_region {s n : ℕ} (G : Topology s n)
    (hK : IsCompact K) (hμ : μ Kᶜ = 0) (hP : FinitePinsker)
    (h : Tendsto (fun m : ℕ => maximalDyadicEntropy μ m / m) atTop (𝓝 1)) :
    RobustRegion G μ ⊆ RobustRegion G (intervalUniform 0 1) := by
  let U := intervalUniform 0 1
  let _ : IsProbabilityMeasure U := (interval_spec (by norm_num : (0:ℝ) < 1)).1
  let δ (j : ℕ) := 1/((j:ℝ)+1)
  have hδ (j : ℕ) : 0 < δ j := by dsimp [δ]; positivity
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  choose k hk using fun j : ℕ => dyadic_deficit_windows hK hμ h (j+1)
    ((δ j)^3/(2*Real.log 2)) (by positivity)
  have hbound (j : ℕ) :
      (((j+1:ℕ):ℝ)-dyadicWindowEntropy μ (k j) (j+1))*Real.log 2 ≤ (δ j)^3/2 := by
    have hh := mul_le_mul_of_nonneg_right (hk j).le hlog.le
    convert hh using 1
    field_simp
  choose J ρ hρ C hC using fun j => dyadic_context hK hμ hP (k j) (j+1) (hδ j) (hbound j)
  let _ (j : ℕ) : IsProbabilityMeasure (ρ j) := hρ j
  have ht : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hpow : Tendsto (fun j : ℕ => ((2:ℝ)^(j+1))⁻¹) atTop (𝓝 0) := by
    simpa only [Function.comp_def,one_div] using
      ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).const_div_atTop 1).comp (tendsto_add_atTop_nat 1)
  apply context_zoom_region G (Z := fun j => ↥(J j) × ℝ) (ρ := fun j => (ρ j).prod U)
    (ν := U) (r := fun j => ((2:ℝ)^(k j))⁻¹) (ε := fun j => δ j+((2:ℝ)^(j+1))⁻¹)
    (fun _ => by positivity) (fun _ => by positivity) (by simpa only [zero_add] using ht.add hpow) C
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [Function.comp_def,ENNReal.ofReal_zero] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp ht)
    (fun _ => zero_le) hC

#print axioms Network.Source.dyadic_context
#print axioms Network.Source.dyadic_entropy_region
end Network.Source
