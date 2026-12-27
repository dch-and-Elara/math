import Network.SourceVaryingOverlap
import Network.SourceVaryingScale

namespace Network.Cantor.Varying.Profile
open Set Filter MeasureTheory
open scoped _root_.Topology ENNReal

variable (P : Profile)

noncomputable def cellLabel (n : ℕ) (x : ℝ) : Fin n → Fin 2 := by
  classical
  exact if h : ∃ w, x ∈ P.cell n w then h.choose else fun _ => 0

theorem cellLabel_eq {n : ℕ} {x : ℝ} {w : Fin n → Fin 2} (hw : x ∈ P.cell n w) :
    P.cellLabel n x = w := by
  classical
  have he : ∃ w, x ∈ P.cell n w := ⟨w,hw⟩
  unfold cellLabel
  rw [dite_eq_left he]
  by_contra hn
  exact (Set.disjoint_left.mp (P.cells_disjoint n hn)) he.choose_spec hw

theorem cellLabel_mem {n : ℕ} {x : ℝ} (hx : x ∈ P.carrier) : x ∈ P.cell n (P.cellLabel n x) := by
  obtain ⟨y,rfl⟩ := hx
  rw [P.cellLabel_eq (P.mem_own_cell y n)]
  exact P.mem_own_cell y n

theorem cellLabel_measurable (n : ℕ) : Measurable (P.cellLabel n) := by
  classical
  apply measurable_to_countable'
  intro w
  let C := ⋃ u, P.cell n u
  have hC : MeasurableSet C := MeasurableSet.iUnion fun u => measurableSet_Icc
  have hw : MeasurableSet (P.cell n w) := measurableSet_Icc
  have h (x : ℝ) (hx : x ∈ C) : P.cellLabel n x = w ↔ x ∈ P.cell n w := by
    obtain ⟨u,hu⟩ := mem_iUnion.mp hx
    rw [P.cellLabel_eq hu]
    exact ⟨fun he => he ▸ hu,fun hv => (P.cellLabel_eq hu).symm.trans (P.cellLabel_eq hv)⟩
  by_cases he : (fun _ : Fin n => (0:Fin 2)) = w
  · convert hw.union hC.compl using 1
    ext x
    by_cases hx : x ∈ C
    · simpa [hx] using h x hx
    · have hn : ¬ ∃ u, x ∈ P.cell n u := by simpa [C] using hx
      simp [cellLabel,hn,he,hx]
  · convert hw using 1
    ext x
    by_cases hx : x ∈ C
    · exact h x hx
    · have hn : ¬ ∃ u, x ∈ P.cell n u := by simpa [C] using hx
      simp [cellLabel,hn,he,show x ∉ P.cell n w from fun hw => hn ⟨w,hw⟩]

theorem cellEntropy (n : ℕ) : Source.entropy P.law (P.cellLabel n) = n*Real.log 2 := by
  let p := atomMass P.law (P.cellLabel n)
  have h (w : Fin n → Fin 2) : p w = ((2:ℝ)⁻¹)^n := by
    have he : P.law (P.cellLabel n ⁻¹' {w}) = P.law (P.cell n w) := by
      apply measure_congr
      filter_upwards [mem_ae_iff.mpr P.law_supported] with x hx
      exact ⟨fun he => (show P.cellLabel n x = w from he) ▸ P.cellLabel_mem hx,
        fun hw => P.cellLabel_eq hw⟩
    simp [p,atomMass,he,P.cell_mass]
  have hs := atomMass_sum P.law (P.cellLabel_measurable n)
  have ht (w) : Real.negMulLog (p w) = p w*(n*Real.log 2) := by
    simp only [h,Real.negMulLog_eq_neg,Real.log_pow,Real.log_inv]
    ring
  change (∑ w, Real.negMulLog (p w)) = _
  simp_rw [ht]
  rw [← Finset.sum_mul,show (∑ w, p w) = 1 from hs,one_mul]

theorem grid_entropy_bounds {r t : ℝ} (hr : 0 < r) (ht : 0 < t) (n : ℕ)
    (hl : r ≤ t*P.len n) (hu : t*P.len n ≤ 1) :
    (n:ℝ) - Real.logb 2 (2/r+4) ≤ gridEntropy P.law t ∧
      gridEntropy P.law t ≤ n+Real.logb 2 4 := by
  classical
  obtain ⟨U,f,hf,he,hgrid⟩ := Source.grid_model P.compact P.law_supported ht
  have hae : ∀ᵐ x ∂P.law, x ∈ P.carrier := mem_ae_iff.mpr P.law_supported
  have hlog := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hlab := P.cellLabel_measurable n
  constructor
  · have hC : 1 ≤ (2/r+4) := by have := div_nonneg (by norm_num : (0:ℝ) ≤ 2) hr.le; linarith
    have hcov (i : ↥U) : ∃ T : Finset (Fin n → Fin 2), (T.card:ℝ) ≤ 2/r+4 ∧
        ∀ x ∈ P.carrier, f x = i → P.cellLabel n x ∈ T := by
      obtain ⟨T,hT,hc⟩ := P.cells_meeting n ((i.val:ℝ)/t) (1/t) (by positivity)
      have hR : (1/t)/P.len n ≤ 1/r := by rw [div_div]; exact one_div_le_one_div_of_le hr hl
      have hT' := (add_le_add (mul_le_mul_of_nonneg_left (add_le_add hR (le_refl 1))
        (by norm_num : (0:ℝ) ≤ 2)) (le_refl 2))
      refine ⟨T,hT.trans (hT'.trans_eq (by ring)),fun x hx hxi => hc _ ⟨x,P.cellLabel_mem hx,?_⟩⟩
      have hfloor : ⌊t*x⌋ = i.val := (he x hx).symm.trans (congrArg Subtype.val hxi)
      have h0 := Int.floor_le (t*x)
      have h1 := Int.lt_floor_add_one (t*x)
      rw [hfloor] at h0 h1
      rw [Metric.mem_closedBall,Real.dist_eq,show x-(i.val:ℝ)/t = (t*x-i.val)/t by field_simp,
        abs_div,abs_of_pos ht,div_le_div_iff_of_pos_right ht,abs_le]
      exact ⟨by linarith,by linarith⟩
    have h := Source.entropy_overlap hae hlab hf hC hcov
    rw [P.cellEntropy n] at h
    rw [hgrid,Real.logb,sub_le_iff_le_add,← add_div,le_div_iff₀ hlog]
    exact h
  · have hcov (w : Fin n → Fin 2) : ∃ T : Finset ↥U, (T.card:ℝ) ≤ 4 ∧
        ∀ x ∈ P.carrier, P.cellLabel n x = w → f x ∈ T := by
      let y := P.leftEnd (prefixBits w) n
      obtain ⟨J,hJ,hc⟩ := Source.floor_range (t*y) 1 zero_le_one
      let T := Finset.univ.filter fun i : ↥U => i.val ∈ J
      refine ⟨T,(Nat.cast_le.mpr (Finset.card_le_card_of_injOn Subtype.val
        (fun i hi => (Finset.mem_filter.mp hi).2) Subtype.val_injective.injOn)).trans
        (by linarith),fun x hx hw => ?_⟩
      have hcell : x ∈ Icc y (y+P.len n) := by
        change x ∈ P.cell n w
        rw [← hw]
        exact P.cellLabel_mem hx
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
      rw [he x hx]
      apply hc
      rw [Real.dist_eq,← mul_sub,abs_mul,abs_of_pos ht,abs_of_nonneg (sub_nonneg.mpr hcell.1)]
      exact (mul_le_mul_of_nonneg_left (by linarith [hcell.2]) ht.le).trans hu
    have h := Source.entropy_overlap hae hf hlab (by norm_num : (1:ℝ) ≤ 4) hcov
    rw [P.cellEntropy n] at h
    rw [hgrid,Real.logb,div_le_iff₀ hlog]
    simpa [add_mul,div_mul_cancel₀ _ hlog.ne'] using h

theorem information {r a : ℝ} (hr : 0 < r) (hr' : r < 1/2)
    (hP : ∀ i, r ≤ P.ratio i) (hlog : a*(-Real.log r) = Real.log 2)
    (hL : Tendsto (fun n : ℕ => Real.log (P.len n)/n) atTop (𝓝 (Real.log r))) :
    HasInformationDimension P.law a := by
  let t' (t : ℝ) := max 2 t
  have ht (t : ℝ) : 0 < t' t := (by norm_num : (0:ℝ) < 2).trans_le (le_max_left _ _)
  let k (t : ℝ) := P.level (1/t' t) (one_div_pos.mpr (ht t))
  have hh (t : ℝ) : r < t' t * P.len (k t) ∧ t' t * P.len (k t) ≤ 1 := by
    obtain ⟨h1,h2⟩ := P.level_comparable hr hP (one_div_pos.mpr (ht t))
      ((div_lt_one (ht t)).mpr ((by norm_num : (1:ℝ) < 2).trans_le (le_max_left _ _)))
    refine ⟨?_,?_⟩
    · have h := mul_lt_mul_of_pos_left h1 (ht t)
      simpa only [mul_comm r (1/t' t),← mul_assoc,mul_one_div_cancel (ht t).ne',one_mul] using h
    · exact (mul_le_mul_of_nonneg_left h2 (ht t).le).trans_eq (mul_one_div_cancel (ht t).ne')
  have hk : Tendsto k atTop atTop := by
    have ht' : Tendsto t' atTop atTop := tendsto_atTop_mono (fun _ => le_max_right _ _) tendsto_id
    apply tendsto_atTop.mpr
    intro m
    filter_upwards [(ht'.const_div_atTop 1).eventually (gt_mem_nhds (P.len_pos m))] with t ht''
    exact P.level_ge _ ht''
  have hk' : Tendsto (fun t => (k t:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hk
  have hle (t : ℝ) : Real.log r ≤ Real.log (t' t)+Real.log (P.len (k t)) := by
    rw [← Real.log_mul (ht t).ne' (P.len_pos _).ne']
    exact Real.log_le_log hr (hh t).1.le
  have hup (t : ℝ) : Real.log (t' t)+Real.log (P.len (k t)) ≤ 0 := by
    rw [← Real.log_mul (ht t).ne' (P.len_pos _).ne',← Real.log_one]
    exact Real.log_le_log (mul_pos (ht t) (P.len_pos _)) (hh t).2
  have hz : Tendsto (fun t => (Real.log (t' t)+Real.log (P.len (k t)))/k t) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le (hk'.const_div_atTop (Real.log r)) tendsto_const_nhds
    · exact fun t => div_le_div_of_nonneg_right (hle t) (Nat.cast_nonneg _)
    · exact fun t => div_nonpos_of_nonpos_of_nonneg (hup t) (Nat.cast_nonneg _)
  have htlog : Tendsto (fun t => Real.log (t' t)/k t) atTop (𝓝 (-Real.log r)) := by
    simpa only [Function.comp_def,add_div,add_sub_cancel_right,zero_sub] using hz.sub (hL.comp hk)
  have hG : Tendsto (fun t => gridEntropy P.law (t' t)/k t) atTop (𝓝 1) := by
    have hlo := (hk'.const_div_atTop (Real.logb 2 (2/r+4))).const_sub 1
    have hhi := (hk'.const_div_atTop (Real.logb 2 4)).const_add 1
    simp only [sub_zero,add_zero] at hlo hhi
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi
    · filter_upwards [hk.eventually (eventually_gt_atTop (0:ℕ))] with t ht0
      have hne : (k t:ℝ) ≠ 0 := by exact_mod_cast ht0.ne'
      have he := (P.grid_entropy_bounds hr (ht t) (k t) (hh t).1.le (hh t).2).1
      simpa only [sub_div,div_self hne] using div_le_div_of_nonneg_right he (Nat.cast_nonneg (k t))
    · filter_upwards [hk.eventually (eventually_gt_atTop (0:ℕ))] with t ht0
      have hne : (k t:ℝ) ≠ 0 := by exact_mod_cast ht0.ne'
      have he := (P.grid_entropy_bounds hr (ht t) (k t) (hh t).1.le (hh t).2).2
      simpa only [add_div,div_self hne] using div_le_div_of_nonneg_right he (Nat.cast_nonneg (k t))
  have hrlog : 0 < -Real.log r := neg_pos.mpr (Real.log_neg hr (by linarith))
  have h := (hG.mul_const (Real.log 2)).div htlog hrlog.ne'
  have heq : (1:ℝ)*Real.log 2/(-Real.log r) = a := by
    rw [one_mul,div_eq_iff hrlog.ne']
    exact hlog.symm
  rw [heq] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (2:ℝ),hk.eventually (eventually_gt_atTop (0:ℕ))] with t ht2 hk0
  have ht' : t' t = t := max_eq_right ht2
  have hk0' : (k t:ℝ) ≠ 0 := by exact_mod_cast hk0.ne'
  have hlogt : Real.log t ≠ 0 := (Real.log_pos ((by norm_num : (1:ℝ) < 2).trans_le ht2)).ne'
  change (gridEntropy P.law (t' t)/k t * Real.log 2)/(Real.log (t' t)/k t) = _
  rw [ht',Real.logb]
  field_simp

#print axioms Network.Cantor.Varying.Profile.grid_entropy_bounds
#print axioms Network.Cantor.Varying.Profile.information
end Network.Cantor.Varying.Profile
