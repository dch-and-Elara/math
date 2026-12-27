import Network.SourceFairRegions

namespace Network.Cantor

open MeasureTheory Filter Finset
open scoped ENNReal _root_.Topology

noncomputable def bitMass (ν : Measure (Fin 2)) (i : Fin 2) := (ν {i}).toReal
noncomputable def bitEntropy (ν : Measure (Fin 2)) := shannonBits (bitMass ν)

theorem bit_sum (ν : Measure (Fin 2)) [IsProbabilityMeasure ν] :
    ∑ i, bitMass ν i = 1 := by
  simpa [atomMass,bitMass] using atomMass_sum ν (measurable_id (α := Fin 2))

theorem bit_nonneg (ν : Measure (Fin 2)) [IsProbabilityMeasure ν] : 0 ≤ bitEntropy ν :=
  div_nonneg (negMulLog_sum_nonneg _ _ (fun _ _ => ENNReal.toReal_nonneg) (bit_sum ν))
    (Real.log_pos (by norm_num)).le

theorem bit_fair : bitEntropy fair = 1 := by
  unfold bitEntropy shannonBits shannon
  simp only [bitMass,fair_mass,Fin.sum_univ_two,ENNReal.toReal_inv,ENNReal.toReal_ofNat,
    Real.negMulLog_eq_neg,Real.log_inv]
  apply (div_eq_iff (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne').mpr
  ring

private theorem product_entropy {j : ℕ} (p : Fin j → Fin 2 → ℝ) (h : ∀ i, ∑ b, p i b = 1) :
    shannon (fun x : Fin j → Fin 2 => ∏ i, p i (x i)) = ∑ i, shannon (p i) := by
  induction j with
  | zero => simp [shannon]
  | succ j ih =>
    let q := fun i : Fin j => p i.succ
    have hq (i : Fin j) := h i.succ
    have hh : ∑ x : Fin j → Fin 2, ∏ i, q i (x i) = 1 := by
      rw [← Fintype.prod_sum q]
      simp [q,h]
    have hi := ih q hq
    unfold shannon at hi ⊢
    rw [← (Fin.consEquiv (fun _ : Fin (j+1) => Fin 2)).sum_comp,Fintype.sum_prod_type,
      Fin.sum_univ_succ (n := j)]
    simp only [Fin.consEquiv_apply,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,
      Real.negMulLog_mul,sum_add_distrib,← mul_sum,← sum_mul]
    unfold q at hh hi
    dsimp only at hi
    rw [hh,h,hi]
    ring

variable {r : ℝ} (hr : 0 < r) (hu : r < 1/2)
  (ν : ℕ → Measure (Fin 2)) [∀ i, IsProbabilityMeasure (ν i)]

theorem level_entropy (j : ℕ) :
    partitionEntropy (tree hr hu) (law r ν) j = ∑ i ∈ range j, bitEntropy (ν i) := by
  have hp (v : Fin j → Fin 2) : atomMass (law r ν) ((tree hr hu).label j)
      (labelIso hr hu j v) = ∏ i : Fin j, bitMass (ν i.val) (v i) := by
    rw [atomMass,cylinder_mass,ENNReal.toReal_prod]
    rfl
  unfold partitionEntropy shannonBits shannon
  rw [← (labelIso hr hu j).sum_comp,← Fin.sum_univ_eq_sum_range]
  simp only [hp,bitEntropy,shannonBits,← sum_div]
  exact congrArg (fun x => x / Real.log 2)
    (product_entropy (fun i : Fin j => bitMass (ν i.val)) (fun i => bit_sum _))

theorem burst_window (l m : ℕ) (h : ∀ i < m, ν (l+i) = fair) :
    windowEntropy (tree hr hu) (law r ν) l m = m := by
  rw [windowEntropy,level_entropy,level_entropy,sum_range_add,add_sub_cancel_left]
  rw [sum_congr rfl (g := fun _ => (1 : ℝ)) fun i hi => by
    rw [h i (mem_range.mp hi),bit_fair]]
  simp

include hr hu in
theorem burst_atomless (h : ∀ m, ∃ l, ∀ i < m, ν (l+i) = fair) :
    NullSingletonClass (law r ν) := by
  let _ := probability hr hu ν
  constructor
  intro x
  have hb (m : ℕ) : (law r ν {x}).toReal ≤ ((2:ℝ)⁻¹)^m := by
    obtain ⟨l,hl⟩ := h m
    let j := l+m
    let T := tree hr hu
    obtain ⟨v,hv⟩ := (labelIso hr hu j).surjective (T.label j x)
    have hh : law r ν {x} ≤ law r ν (T.label j ⁻¹' {labelIso hr hu j v}) :=
      measure_mono (Set.singleton_subset_iff.mpr hv.symm)
    have hle := ENNReal.toReal_mono (measure_ne_top _ _) hh
    unfold T at hle
    rw [cylinder_mass,ENNReal.toReal_prod] at hle
    refine hle.trans ?_
    let w (i : ℕ) : Fin 2 := if hi : i < j then v ⟨i,hi⟩ else 0
    let f (i : ℕ) := bitMass (ν i) (w i)
    have he : ∏ i : Fin j, (ν i.val {v i}).toReal = ∏ i ∈ range j, f i := by
      rw [← Fin.prod_univ_eq_prod_range]
      exact prod_congr rfl fun i _ => by simp [f,w,bitMass]
    rw [he,prod_range_add]
    have h1 : ∏ i ∈ range l, f i ≤ 1 := prod_le_one₀ (fun _ _ => ENNReal.toReal_nonneg)
      (fun _ _ => measureReal_le_one)
    have h2 : ∏ i ∈ range m, f (l+i) = ((2:ℝ)⁻¹)^m := by
      rw [prod_congr rfl (g := fun _ => (2:ℝ)⁻¹) (fun i hi => by
        simp [f,bitMass,hl i (mem_range.mp hi)])]
      simp
    rw [h2]
    exact mul_le_of_le_one_left (by positivity) h1
  have hz := ge_of_tendsto (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 2⁻¹) (by norm_num)) (Eventually.of_forall hb)
  exact (ENNReal.toReal_eq_zero_iff _ |>.mp (le_antisymm hz ENNReal.toReal_nonneg)).resolve_right
    (measure_ne_top _ _)

#print axioms Network.Cantor.level_entropy
#print axioms Network.Cantor.burst_atomless
end Network.Cantor
