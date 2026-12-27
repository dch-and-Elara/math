import Network.SourceEntropy

namespace Network.Source

open MeasureTheory Finset
variable {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
  [MeasurableSingletonClass X] [MeasurableSingletonClass Y] [Fintype X] [Fintype Y]
  {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [MeasurableSpace Y] [MeasurableSingletonClass Y] in
theorem mass_average {f : Ω → X} (hf : Measurable f) (g : X → Y) (w : Y → ℝ) :
    ∑ i, atomMass μ f i * w (g i) = ∑ j, atomMass μ (g ∘ f) j * w j := by
  classical
  rw [← atom_map (μ := μ) (g := g ∘ f) hf g (Filter.Eventually.of_forall fun _ => rfl),← sum_fiberwise univ g]
  apply sum_congr rfl
  intro j _
  rw [marginalMass,sum_mul]
  exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]

theorem entropy_joint {f : Ω → X} (hf : Measurable f) {g : Ω → Y} (hg : Measurable g) :
    entropy μ (fun x => (f x,g x)) ≤ entropy μ f + entropy μ g := by
  classical
  let z := fun x => (f x,g x)
  have hz : Measurable z := hf.prodMk hg
  let p := atomMass μ z
  let q := atomMass μ f
  let r := atomMass μ g
  have hp : ∑ i, p i = 1 := atomMass_sum μ hz
  have hqr : ∑ i : X × Y, q i.1 * r i.2 = 1 := by
    rw [Fintype.sum_prod_type]
    simp only [q,r,← mul_sum,atomMass_sum μ hg,mul_one,atomMass_sum μ hf]
  have hle (i : X × Y) : Real.negMulLog (p i) ≤
      q i.1*r i.2 - p i + (p i * (-Real.log (q i.1)) + p i * (-Real.log (r i.2))) := by
    rcases (atomMass_nonneg μ z i).eq_or_lt with h|h
    · change 0 = p i at h
      simp only [← h,Real.negMulLog_zero,zero_mul,sub_zero,add_zero]
      exact mul_nonneg (atomMass_nonneg _ _ _) (atomMass_nonneg _ _ _)
    have hq : 0 < q i.1 := h.trans_le (ENNReal.toReal_mono (measure_ne_top _ _)
      (measure_mono (fun _ he => congrArg Prod.fst (show z _ = i from he))))
    have hr : 0 < r i.2 := h.trans_le (ENNReal.toReal_mono (measure_ne_top _ _)
      (measure_mono (fun _ he => congrArg Prod.snd (show z _ = i from he))))
    change 0 < p i at h
    have hh := Real.log_le_sub_one_of_pos (div_pos (mul_pos hq hr) h)
    have h1 := mul_le_mul_of_nonneg_left hh h.le
    rw [Real.log_div (by positivity) h.ne',Real.log_mul hq.ne' hr.ne',mul_sub (p i) (_ / _),
      mul_div_cancel₀ _ h.ne'] at h1
    simp only [Real.negMulLog_eq_neg]
    linarith
  have hh := sum_le_sum (s := univ) fun i _ => hle i
  have h1 := mass_average (μ := μ) hz Prod.fst (fun i => -Real.log (q i))
  have h2 := mass_average (μ := μ) hz Prod.snd (fun i => -Real.log (r i))
  rw [sum_add_distrib,sum_sub_distrib,hqr,hp,sub_self,zero_add,sum_add_distrib,h1,h2] at hh
  simpa only [p,q,r,z,Function.comp_def,mul_neg,Real.negMulLog_eq_neg,entropy,shannon] using hh

theorem entropy_vector {d : ℕ} {f : Ω → Fin d → X} (hf : Measurable f) :
    entropy μ f ≤ ∑ i, entropy μ (fun x => f x i) := by
  induction d with
  | zero =>
    simpa using entropy_bound (μ := μ) hf
  | succ d ih =>
    have h0 := (measurable_pi_apply (0 : Fin (d+1))).comp hf
    let t := fun x (i : Fin d) => f x i.succ
    have ht : Measurable t := Measurable.of_eval fun i => (measurable_pi_apply i.succ).comp hf
    have he := entropy_map (μ := μ) (g := f) (h0.prodMk ht) (fun p => Fin.cons p.1 p.2)
      (Filter.Eventually.of_forall fun x => by funext i; cases i using Fin.cases <;> simp [t])
    rw [Fin.sum_univ_succ]
    exact (he.trans (entropy_joint h0 ht)).trans (add_le_add le_rfl (ih ht))

theorem entropy_iid {a : ℕ} {L : ℝ → Fin a} {ν : Measure ℝ} [IsProbabilityMeasure ν] (hL : Measurable L)
    (d : ℕ) :
    entropy (Measure.pi (fun _ : Fin d => ν)) (wordLabel L) = d*entropy ν L := by
  let p := atomMass ν L
  have hp : ∑ i, p i = 1 := atomMass_sum ν hL
  have he : atomMass (Measure.pi (fun _ : Fin d => ν)) (wordLabel L) =
      fun x => wordMass p x := by
    funext x
    simpa only [atomMass,p,Finset.coe_singleton,sum_singleton,measureReal_def] using
      wordLabel_preimage ν hL ({x} : Finset (Fin d → Fin a))
  unfold entropy
  rw [he]
  change shannon (fun x : Fin d → Fin a => wordMass p x) = d * shannon p
  clear he
  induction d with
  | zero => simp [shannon,wordMass]
  | succ d ih =>
    unfold shannon at *
    rw [← (Fin.consEquiv (fun _ : Fin (d+1) => Fin a)).sum_comp,Fintype.sum_prod_type]
    simp only [Fin.consEquiv_apply,wordMass,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,
      Real.negMulLog_mul,sum_add_distrib,← mul_sum,← sum_mul]
    simp only [wordMass] at ih
    have h := wordMass_sum p hp d
    unfold wordMass at h
    rw [h,hp,ih,Nat.cast_succ]
    ring

#print axioms Network.Source.entropy_iid
#print axioms Network.Source.entropy_vector
end Network.Source
