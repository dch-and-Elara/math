import Network.SourceGrid
import Network.FormatConverseMesh

namespace Network.Source
open Filter Set MeasureTheory
open scoped _root_.Topology NNReal

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

theorem grid_prefix_loss (hμ : μ (Icc (0:ℝ) 1)ᶜ = 0) (n : ℕ) :
    gridEntropy μ ((2:ℝ)^n) ≤ formatPrefixEntropy μ 2 n + 1 := by
  classical
  let t := (2:ℝ)^n
  have ht : 0 < t := by unfold t; positivity
  obtain ⟨W,g,hg,hval,hgrid⟩ := grid_model isCompact_Icc hμ ht
  have hcov (i : Fin (2^n)) : ∃ T : Finset ↥W, (T.card:ℝ) ≤ 2 ∧
      ∀ x ∈ Icc (0:ℝ) 1, formatPrefix 2 n x = i → g x ∈ T := by
    let I : Finset ℤ := {(i.val:ℤ),(i.val:ℤ)+1}
    let T := Finset.univ.filter fun z : ↥W => z.val ∈ I
    have hI : I.card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
    refine ⟨T,Nat.cast_le.mpr ((Finset.card_le_card_of_injOn Subtype.val
      (fun _ hz => (Finset.mem_filter.mp hz).2) Subtype.val_injective.injOn).trans hI),?_⟩
    intro x hx hi
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    rw [hval x hx]
    have hip : prefixIndex 2 n x = i.val := congrArg Fin.val hi
    by_cases hx' : x = 1
    · subst x
      rw [prefixIndex_one] at hip
      have he : ⌊t*1⌋ = (i.val:ℤ)+1 := by
        have h2 : 0 < (2:ℕ)^n := by positivity
        have h3 : i.val+1 = (2:ℕ)^n := by omega
        rw [mul_one,show t = ((2^n:ℕ):ℝ) by simp [t],Int.floor_natCast]
        exact_mod_cast h3.symm
      exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr he)
    · have he := prefixIndex_of_lt_one (by decide : 0 < (2:ℕ)) n hx.1 (lt_of_le_of_ne hx.2 hx')
      have hz : 0 ≤ ⌊t*x⌋ := Int.floor_nonneg.mpr (mul_nonneg ht.le hx.1)
      have hh : ⌊t*x⌋ = i.val := by
        change prefixIndex 2 n x = ⌊t*x⌋₊ at he
        rw [← hip,he,← Int.floor_toNat,Int.toNat_of_nonneg hz]
      simp [I,hh]
  have h := entropy_overlap (mem_ae_iff.mpr hμ : ∀ᵐ x ∂μ, x ∈ Icc (0:ℝ) 1)
    hg (formatPrefix_measurable 2 n) (by norm_num : (1:ℝ) ≤ 2) hcov
  rw [hgrid]
  change entropy μ g / Real.log 2 ≤ entropy μ (formatPrefix 2 n) / Real.log 2 + 1
  have hp := Real.log_pos (by norm_num : (1:ℝ) < 2)
  rw [div_le_iff₀ hp,add_mul,div_mul_cancel₀ _ hp.ne',one_mul]
  exact h

set_option maxHeartbeats 1300000 in
/-- The compact-law information-dimension lower bound for the actual balanced
    single-broadcast limits, using the finite shifted-grid outer conversion. -/
theorem balanced_entropy_rate_lower {s : ℕ} {S : SideInfo s} (hs : 0 < s)
    (hμ : μ (Icc (0:ℝ) 1)ᶜ = 0) {a β c : ℝ} (ha : 0 < a) (hI : HasInformationDimension μ a)
    (hβ : ∀ {d b} (g : IndexBinary S d b), 0 < d → IndexExact univ g → β*d ≤ b)
    (hc : c ∈ closure (FormatBalancedDAGLimits S μ)) : β*a ≤ c := by
  have hsub : FormatIndexRMSLimits S μ ⊆ Ici (β*a) := by
    rintro ρ ⟨R,L,d,b,f,hR,hd,hdt,hf,he,hr⟩
    let u (n : ℕ) := gridEntropy μ ((2:ℝ)^n) - (6/Real.log 2+6)
    have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hn : Tendsto (fun n : ℕ => ((n:ℝ)+1)) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    have he' : Tendsto (fun n : ℕ => gridEntropy μ ((2:ℝ)^n) / n) atTop (𝓝 a) := by
      have h := hI.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2))
      simpa [Function.comp_def,Real.logb_pow,Real.logb_self_eq_one (by norm_num : (1:ℝ) < 2)] using h
    have hratio : Tendsto (fun n : ℕ => (n:ℝ)/(n+1)) atTop (𝓝 1) := by
      have hh := (hn.const_div_atTop 1).const_sub 1
      simp only [sub_zero] at hh
      apply hh.congr
      intro n
      field_simp
      ring
    have hu : Tendsto (fun n : ℕ => u n/(n+1)) atTop (𝓝 a) := by
      have hh := (he'.mul hratio).sub (hn.const_div_atTop (6/Real.log 2+6))
      simp only [mul_one,sub_zero] at hh
      apply hh.congr'
      filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn'
      have hh' : (n:ℝ) ≠ 0 := by exact_mod_cast hn'.ne'
      change gridEntropy μ ((2:ℝ)^n)/n*(n/(n+1))-(6/Real.log 2+6)/(n+1) = _
      unfold u
      rw [sub_div]
      field_simp
    have hρ : 0 ≤ ρ := ge_of_tendsto hr (Eventually.of_forall fun j =>
      div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    obtain ⟨C,hC⟩ := exists_nat_gt (8*R*((L:ℝ)+1)+3)
    let W (n : ℕ) := n + 2*Nat.clog 2 (n+1)+Nat.clog 2 C
    have hlim : Tendsto (fun n : ℕ => ρ*((W n:ℕ):ℝ)/(n+1)) atTop (𝓝 ρ) := by
      simpa [W,mul_div_assoc] using (format_mesh_overhead_negligible C).const_mul ρ
    have htiny : Tendsto (fun n : ℕ => ((2:ℝ)^s * s)/((n:ℝ)+1)) atTop (𝓝 0) := hn.const_div_atTop _
    apply le_of_tendsto_of_tendsto (hu.const_mul β) hlim
    filter_upwards [hu.eventually (lt_mem_nhds ha),htiny.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))]
      with n hun hsmall
    let A := ((2:ℝ)^n)⁻¹
    let m := (n+1)^2
    let τ : ℝ := 1/(n+1:ℝ)
    let t := A/(2*((n:ℝ)+1)^2)
    let η := formatConverseMesh n L
    have hA : 0 < A := by unfold A; positivity
    have ht : 0 < t := by unfold t; positivity
    have hη : 0 < η := by unfold η formatConverseMesh; positivity
    have hτ : 0 < τ := by unfold τ; positivity
    have hup : 0 < u n := (div_pos_iff_of_pos_right (by positivity : (0:ℝ) < n+1)).mp hun
    have hm : 0 < m := by unfold m; positivity
    have hm' : (m:ℝ) = ((n:ℝ)+1)^2 := by unfold m; push_cast; rfl
    have htm : 2*t ≤ A/m := by unfold t; rw [hm']; field_simp; norm_num
    obtain ⟨j,hj⟩ := format_shift_exists μ hA hm htm
    let z := A*j.val/m
    have hz : z ∈ Icc 0 A := by
      refine ⟨by unfold z; positivity,?_⟩
      apply (div_le_iff₀ (Nat.cast_pos.mpr hm)).mpr
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr j.isLt.le) hA.le
    have hgain : (L:ℝ)*η ≤ t/2 := by
      change (L:ℝ)*(t/(2*((L:ℝ)+1))) ≤ t/2
      rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have hbound : (2:ℝ)^s*(s/τ)*μ.real {x | ¬ FormatCellMargin z A t x} < 1/2 := by
      refine (mul_le_mul_of_nonneg_left hj (by positivity)).trans_lt ?_
      rw [hm']
      have heq : (2:ℝ)^s*(s/τ)*(1/((n:ℝ)+1)^2) = ((2:ℝ)^s*s)/((n:ℝ)+1) := by
        unfold τ
        field_simp
      rwa [heq]
    have hprefix := grid_prefix_loss hμ n
    have hshift := format_shifted_entropy_lower μ hμ n hz
    have hb : Real.log (((2*2^n+1:ℕ):ℝ)+1) ≤ ((n:ℝ)+2)*Real.log 2 := by
      have hB : (((2*2^n+1:ℕ):ℝ)+1) ≤ (2:ℝ)^(n+2) := by
        push_cast
        rw [pow_add]
        norm_num
        linarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := n)]
      have h := Real.log_le_log (by positivity : (0:ℝ) < ((2*2^n+1:ℕ):ℝ)+1) hB
      simpa [Real.log_pow,Nat.cast_add,add_mul] using h
    have hpen : (2*τ)*Real.log (((2*2^n+1:ℕ):ℝ)+1) ≤ 4*Real.log 2 := by
      apply (mul_le_mul_of_nonneg_left hb (by positivity)).trans
      have hcoef : 2*τ*((n:ℝ)+2) ≤ 4 := by
        have hh : 2*((n:ℝ)+2)/((n:ℝ)+1) ≤ 4 :=
          (div_le_iff₀ (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
        convert hh using 1
        unfold τ
        ring
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hcoef hl.le
    have hbits : u n * Real.log 2 ≤ shannon (atomMass μ (formatFiniteShift (2^n) z A)) -
        6-(2*τ)*Real.log (((2*2^n+1:ℕ):ℝ)+1) := by
      unfold shannonBits at hshift
      have h'' := mul_le_mul_of_nonneg_right (hprefix.trans (add_le_add hshift (le_refl 1))) hl.le
      simp only [add_mul,div_mul_cancel₀ _ hl.ne',one_mul] at h''
      change gridEntropy μ ((2:ℝ)^n)*Real.log 2 ≤
        shannon (atomMass μ (formatFiniteShift (2^n) z A)) + Real.log 2 + Real.log 2 at h''
      unfold u
      rw [sub_mul,add_mul,div_mul_cancel₀ _ hl.ne']
      linarith
    have hrate := format_resolution_rate_lower hμ hs f hdt hf he hr hβ hη hA ht hτ hgain hup (2^n) hbits hbound
    have hw := format_mesh_wire_bound hR L hC.le n
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (hrate.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hw) hρ))
      (by positivity : (0:ℝ) ≤ n+1)
  exact closure_minimal hsub isClosed_Ici (format_balanced_robust_index S μ hc)

#print axioms Network.Source.balanced_entropy_rate_lower
end Network.Source
