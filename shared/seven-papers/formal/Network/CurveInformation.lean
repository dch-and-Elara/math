import Network.CurveLaw
import Network.SourceGrid

namespace Network
open Set Finset Filter MeasureTheory
open scoped _root_.Topology
noncomputable section
set_option maxHeartbeats 650000

/-- Joint grid entropy of the signed coordinatewise floor of an actual vector law. -/
def curveVectorGridEntropy {d : ℕ} (μ : Measure (Block d)) (r : ℝ) : ℝ :=
  (∑' z : Fin d → ℤ, Real.negMulLog (atomMass μ (fun x j => ⌊r*x j⌋) z)) / Real.log 2

def CurveInformationDimension {d : ℕ} (μ : Measure (Block d)) (a : ℝ) : Prop :=
  Tendsto (fun r : ℝ => curveVectorGridEntropy μ r / Real.logb 2 r) atTop (𝓝 a)

private theorem finite_entropy {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] [Countable Y] (μ : Measure X) {K : Set X} (hμ : μ Kᶜ = 0)
    (q : X → Y) (hq : Measurable q) (U : Finset Y) (u : ↥U)
    (hU : ∀ x ∈ K, q x ∈ U) :
    ∃ f : X → ↥U, Measurable f ∧ (∀ x ∈ K, (f x).val = q x) ∧
      (∑' z, Real.negMulLog (atomMass μ q z)) = Source.entropy μ f := by
  classical
  let label (y : Y) : ↥U := if h : y ∈ U then ⟨y,h⟩ else u
  let f := label ∘ q
  have he (x) (hx : x ∈ K) : (f x).val = q x := by simp [f,label,hU x hx]
  refine ⟨f,(measurable_of_countable label).comp hq,he,?_⟩
  unfold Source.entropy shannon
  rw [tsum_eq_sum (s := U),← U.sum_attach,attach_eq_univ]
  · apply sum_congr rfl
    intro z _
    congr 1
    unfold atomMass
    congr 1
    apply measure_congr
    filter_upwards [ae_iff.mpr hμ] with x hx
    change q x = z.val ↔ f x = z
    rw [← he x hx,Subtype.val_inj]
  · intro z hz
    have hz0 : μ (q ⁻¹' {z}) = 0 := by
      apply measure_mono_null (t := Kᶜ) _ hμ
      intro x hx hK
      have heq : q x = z := hx
      exact hz (heq ▸ hU x hK)
    simp [atomMass,hz0]

private theorem curve_finite_grid {m : ℕ} (a : Fin m → ℝ) (r : ℝ) :
    ∃ (U : Finset (Fin (m+1) → ℤ)) (f : ℝ → ↥U), Measurable f ∧
      (∀ t ∈ Icc (0:ℝ) 1, ∀ j, (f t).val j = ⌊r*formatCurve a t j⌋) ∧
      curveVectorGridEntropy (curveLaw a) r = Source.entropy formatUnitUniform f / Real.log 2 := by
  classical
  let q (x : Block (m+1)) (j : Fin (m+1)) : ℤ := ⌊r*x j⌋
  have hq : Measurable q := Measurable.of_eval fun j =>
    (measurable_const.mul (measurable_pi_apply j)).floor
  have bound (j : Fin (m+1)) : ∃ U : Finset ℤ, ∀ t ∈ Icc (0:ℝ) 1, q (formatCurve a t) j ∈ U := by
    let v (t : ℝ) := r*formatCurve a t j
    have hv : Continuous v := continuous_const.mul ((continuous_apply j).comp (curve_continuous a))
    obtain ⟨C,hC,h⟩ := (isCompact_Icc.image hv).isBounded.exists_pos_norm_le
    obtain ⟨U,_,hU⟩ := Source.floor_range 0 C hC.le
    exact ⟨U,fun t ht => hU _ (by rw [dist_zero_right]; exact h _ ⟨t,ht,rfl⟩)⟩
  choose W hW using bound
  let U := Fintype.piFinset W
  have hU (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : q (formatCurve a t) ∈ U :=
    Fintype.mem_piFinset.mpr fun j => hW j t ht
  obtain ⟨f,hf,he,hE⟩ := finite_entropy formatUnitUniform formatUnitUniform_supported
    (q ∘ formatCurve a) (hq.comp (curve_continuous a).measurable) U ⟨_,hU 0 (by simp)⟩ hU
  have hmap (z : Fin (m+1) → ℤ) : atomMass (curveLaw a) q z = atomMass formatUnitUniform (q ∘ formatCurve a) z := by
    unfold atomMass curveLaw
    rw [Measure.map_apply (curve_continuous a).measurable (hq (measurableSet_singleton _))]
    rfl
  exact ⟨U,f,hf,fun t ht j => congrFun (he t ht) j,by
    change (∑' z, Real.negMulLog (atomMass (curveLaw a) q z)) / Real.log 2 = _
    simp_rw [hmap]
    rw [hE]⟩

private theorem same_floor_close {x y r : ℝ} (hr : 0 < r) (h : ⌊r*x⌋ = ⌊r*y⌋) :
    r * dist x y ≤ 1 := by
  have hx := Int.floor_le (r*x)
  have hy := Int.floor_le (r*y)
  have hx' := Int.lt_floor_add_one (r*x)
  have hy' := Int.lt_floor_add_one (r*y)
  rw [h] at hx hx'
  rw [Real.dist_eq,← abs_of_pos hr,← abs_mul,mul_sub,abs_le]
  constructor <;> linarith

/-- The parameter floor is a function of the vector floor. Conditionally
on it there are uniformly boundedly many vector grid cells. -/
theorem curve_entropy_overlap {m : ℕ} (a : Fin m → ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 0 < r →
      formatFloorEntropy formatUnitUniform r ≤ curveVectorGridEntropy (curveLaw a) r ∧
      curveVectorGridEntropy (curveLaw a) r ≤ formatFloorEntropy formatUnitUniform r + C := by
  classical
  obtain ⟨L,hL,hlip⟩ := curve_lipschitz a
  let M := (2*L+2)^(m+1)
  have hM : 1 ≤ M := one_le_pow₀ (by linarith)
  refine ⟨Real.logb 2 M,div_nonneg (Real.log_nonneg hM) (by positivity),?_⟩
  intro r hr
  obtain ⟨U,f,hf,he,hE⟩ := curve_finite_grid a r
  let g := formatFloorLabel r
  have hg := formatFloorLabel_measurable r
  have hgval (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : ((g t).val : ℤ) = ⌊r*t⌋ :=
    (congrArg (fun k : ℕ => (k:ℤ)) (formatFloorLabel_value hr.le ht)).trans
      (Int.natCast_floor_eq_floor (mul_nonneg hr.le ht.1))
  let read (z : ↥U) : Fin (⌈r⌉₊+1) := ⟨min ⌈r⌉₊ (z.val 0).toNat, Nat.lt_succ_of_le (min_le_left _ _)⟩
  have hread : ∀ᵐ t ∂formatUnitUniform, read (f t) = g t := by
    filter_upwards [ae_iff.mpr formatUnitUniform_supported] with t ht
    apply Fin.ext
    change min ⌈r⌉₊ ((f t).val 0).toNat = _
    rw [he t ht 0,formatCurve_parameter,Int.floor_toNat]
    rfl
  have hsmall (i : Fin (⌈r⌉₊+1)) : ∃ V : Finset ↥U, (V.card : ℝ) ≤ M ∧
      ∀ t ∈ Icc (0:ℝ) 1, g t = i → f t ∈ V := by
    by_cases h : ∃ y ∈ Icc (0:ℝ) 1, g y = i
    · obtain ⟨y,hy,hy'⟩ := h
      have hU (j : Fin (m+1)) : ∃ W : Finset ℤ, (W.card : ℝ) ≤ 2*L+2 ∧
          ∀ t ∈ Icc (0:ℝ) 1, g t = i → (f t).val j ∈ W := by
        obtain ⟨W,hW,hb⟩ := Source.floor_range (r*formatCurve a y j) L (zero_le_one.trans hL)
        refine ⟨W,hW,fun t ht hgt => ?_⟩
        rw [he t ht j]
        apply hb
        have hsame : ⌊r*t⌋ = ⌊r*y⌋ := by rw [← hgval t ht,← hgval y hy,hgt,hy']
        have h := same_floor_close hr hsame
        have hi := (dist_le_pi_dist _ _ j).trans (hlip t ht y hy)
        rw [Real.dist_eq,← mul_sub,abs_mul,abs_of_pos hr,← Real.dist_eq]
        calc
          _ ≤ r*(L*dist t y) := mul_le_mul_of_nonneg_left hi hr.le
          _ = L*(r*dist t y) := by ring
          _ ≤ L := by simpa using mul_le_mul_of_nonneg_left h (zero_le_one.trans hL)
      choose W hW hmem using hU
      let V := univ.filter fun z : ↥U => z.val ∈ Fintype.piFinset W
      have hc : V.card ≤ (Fintype.piFinset W).card := card_le_card_of_injOn Subtype.val
        (fun _ hv => (mem_filter.mp hv).2) Subtype.val_injective.injOn
      refine ⟨V, (Nat.cast_le.mpr hc).trans ?_, fun t ht hgt => mem_filter.mpr
        ⟨mem_univ _, Fintype.mem_piFinset.mpr (fun j => hmem j t ht hgt)⟩⟩
      rw [Fintype.card_piFinset,Nat.cast_prod]
      simpa only [Finset.prod_const,Fintype.card_fin,Finset.card_univ,M] using
        Finset.prod_le_prod₀ (s := (univ : Finset (Fin (m+1)))) (f := fun j => ((W j).card : ℝ))
          (g := fun _ => 2*L+2) (fun j _ => Nat.cast_nonneg (W j).card) (fun j _ => hW j)
    · exact ⟨∅,by simp; linarith,fun t ht hgt => (h ⟨t,ht,hgt⟩).elim⟩
  rw [hE]
  change Source.entropy formatUnitUniform g / Real.log 2 ≤ _ ∧ _
  have hlog : 0 ≤ Real.log 2 := by positivity
  refine ⟨div_le_div_of_nonneg_right (Source.entropy_map hf read hread) hlog,?_⟩
  change Source.entropy formatUnitUniform f / Real.log 2 ≤
    Source.entropy formatUnitUniform g / Real.log 2 + Real.logb 2 M
  rw [Real.logb,← add_div]
  exact div_le_div_of_nonneg_right
    (Source.entropy_overlap (ae_iff.mpr formatUnitUniform_supported) hf hg hM hsmall) hlog

private theorem uniform_prefix (n : ℕ) : formatPrefixEntropy formatUnitUniform 2 n = n := by
  unfold formatPrefixEntropy shannonBits shannon
  simp_rw [format_unit_uniform_prefix_mass, Real.negMulLog, Real.log_inv, Real.log_pow, neg_mul_neg]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hn : (2:ℝ)^n ≠ 0 := by positivity
  have hl : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  field_simp

private theorem uniform_floor_bounds {r : ℝ} (hr : 1 ≤ r) :
    Real.logb 2 r - (1+Real.logb 2 4) ≤ formatFloorEntropy formatUnitUniform r ∧
    formatFloorEntropy formatUnitUniform r ≤ Real.logb 2 r + Real.logb 2 4 := by
  let n := Nat.log 2 ⌊r⌋₊
  have hf : ⌊r⌋₊ ≠ 0 := (Nat.floor_pos.mpr hr).ne'
  have hlo : (2:ℝ)^n ≤ r :=
    (show (2:ℝ)^n ≤ (⌊r⌋₊ : ℝ) by exact_mod_cast Nat.pow_log_le_self 2 hf).trans
      (Nat.floor_le (by linarith))
  have hhi : r < (2:ℝ)^(n+1) := (Nat.lt_floor_add_one r).trans_le (by
    have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) ⌊r⌋₊
    exact_mod_cast Nat.succ_le_of_lt h)
  have hH := format_floor_dyadic_entropy formatUnitUniform formatUnitUniform_supported n hlo
    (by simpa only [pow_succ'] using hhi.le)
  rw [uniform_prefix] at hH
  have h₁ := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by positivity) hlo
  have h₂ := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by linarith : 0 < r) hhi.le
  simp only [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1:ℝ)<2),mul_one,Nat.cast_add,Nat.cast_one] at h₁ h₂
  constructor <;> linarith [hH.1,hH.2]

theorem curve_information_dimension {m : ℕ} (a : Fin m → ℝ) : CurveInformationDimension (curveLaw a) 1 := by
  obtain ⟨C,hC,h⟩ := curve_entropy_overlap a
  have hd := Real.tendsto_logb_atTop (by norm_num : (1:ℝ)<2)
  have hl := tendsto_const_nhds (x := (1:ℝ)) |>.sub (hd.const_div_atTop (1+Real.logb 2 4))
  have hu := tendsto_const_nhds (x := (1:ℝ)) |>.add (hd.const_div_atTop (Real.logb 2 4+C))
  rw [sub_zero] at hl
  rw [add_zero] at hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
  · filter_upwards [eventually_gt_atTop (1:ℝ)] with r hr
    have hlog := Real.logb_pos (by norm_num : (1:ℝ)<2) hr
    simpa only [sub_div,div_self hlog.ne'] using div_le_div_of_nonneg_right
      ((uniform_floor_bounds hr.le).1.trans (h r (by linarith)).1) hlog.le
  · filter_upwards [eventually_gt_atTop (1:ℝ)] with r hr
    have hlog := Real.logb_pos (by norm_num : (1:ℝ)<2) hr
    simpa only [add_div,div_self hlog.ne',add_assoc] using div_le_div_of_nonneg_right
      ((h r (by linarith)).2.trans (add_le_add (uniform_floor_bounds hr.le).2 (le_refl C))) hlog.le

end
#print axioms curve_entropy_overlap
#print axioms curve_information_dimension
end Network
