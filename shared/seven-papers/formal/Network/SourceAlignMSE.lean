import Network.SourceAlignPorts
import Network.SourceMixture
import Mathlib.Probability.ProductMeasure

namespace Network.Source
open Set Filter MeasureTheory
open scoped _root_.Topology ENNReal

variable {s : ℕ} {V : Type} (S : SideGraph V) (e : V ≃ Fin s)
  {d : Fin s → ℕ} {b : Fin (s+1) → ℕ}

theorem interval_unit_def : intervalUniform 0 1 = volume.restrict (Icc (0:ℝ) 1) := by
  simp [intervalUniform,Real.volume_Icc]

instance interval_unit_prob : IsProbabilityMeasure (intervalUniform 0 1) :=
  (interval_spec (by norm_num : (0:ℝ) < 1)).1

theorem unflatten_preserving :
    MeasurePreserving (unflatten (d := d)) (Align.uniform (SourceCoord d)) (iidSource (intervalUniform 0 1) d) := by
  have h := Measure.infinitePi_map_piCurry (fun (i : Fin s) (_ : Fin (d i)) => intervalUniform 0 1)
  simp only [Measure.infinitePi_eq_pi] at h
  refine ⟨by unfold unflatten; fun_prop,?_⟩
  unfold Align.uniform iidSource
  simp_rw [← interval_unit_def]
  exact h

def demandEquiv (T : SideInfo s) : DemandGate (indexDAG T) ≃ Fin s where
  toFun := demandGroup _
  invFun i := ⟨i.succ,by simp [indexDAG]⟩
  left_inv := by
    intro v
    rcases v with ⟨v,hv⟩
    cases v using Fin.cases with
    | zero => simp [indexDAG] at hv
    | succ i => rfl
  right_inv _ := rfl

theorem align_size : Align.size (SourceCoord d) = ∑ i, (d i : ℝ) := by
  simp [Align.size,Fintype.card_sigma]

private theorem demandSum (f : Analog (indexDAG (numberedSide S e)) d b)
    (x : Align.Vec (SourceCoord d)) :
    let G := indexDAG (numberedSide S e)
    (∑ v : DemandGate G, ∑ k : Fin (outputDim G d b v), ENNReal.ofReal
      ((run G f (unflatten x) v k - wanted G (demandGroup_spec G v) (unflatten x) k)^2)) =
        ENNReal.ofReal (Align.err (alignCode S e f) x) := by
  let G := indexDAG (numberedSide S e)
  dsimp only
  unfold Align.err Align.sq
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _),Fintype.sum_sigma]
  apply Fintype.sum_equiv (demandEquiv (numberedSide S e))
  intro v
  rcases v with ⟨v,hv⟩
  cases v using Fin.cases with
  | zero => simp [indexDAG] at hv
  | succ i =>
    let h : outputDim G d b i.succ = d i := by simp [G,indexDAG,outputDim]
    apply Fintype.sum_equiv (finCongr h)
    intro k
    rw [alignCode_realized S e]
    change ENNReal.ofReal ((run G f (unflatten x) i.succ k-x ⟨i,Fin.cast h k⟩)^2) =
      ENNReal.ofReal ((run G f (unflatten x) i.succ (Fin.cast h.symm (Fin.cast h k))-
        x ⟨i,Fin.cast h k⟩)^2)
    simp

theorem align_mse {f : Analog (indexDAG (numberedSide S e)) d b} {L : Fin (s+1) → NNReal}
    (hL : Gains (indexDAG (numberedSide S e)) L f) (hd : 0 < Align.size (SourceCoord d)) :
    ENNReal.ofReal (Align.mse (alignCode S e f)) = normalizedMSE (indexDAG (numberedSide S e))
      (intervalUniform 0 1) f := by
  let G := indexDAG (numberedSide S e)
  let C := alignCode S e f
  let K : ℝ := (runGain G L 0:ℝ) + ∑ v, (L v:ℝ)
  have hK (v) : (L v:ℝ) ≤ K := by
    unfold K
    exact (Finset.single_le_sum (f := fun v => (L v:ℝ)) (fun _ _ => NNReal.coe_nonneg _)
      (Finset.mem_univ v)).trans (le_add_of_nonneg_left (runGain G L 0).coe_nonneg)
  have hGain := alignCode_gain S e hL hK (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => NNReal.coe_nonneg _))
  have hc : Continuous (Align.err C) := by
    unfold Align.err Align.sq
    refine continuous_finsetSum _ fun i _ => ?_
    have h := hGain.cr.comp (hGain.cs.prodMk continuous_id)
    exact (((continuous_apply i).comp h).sub (continuous_apply i)).pow _
  have hi : Integrable (Align.err C) (Align.uniform (SourceCoord d)) := by
    have h : Align.uniform (SourceCoord d) = volume.restrict (univ.pi fun _ => Icc (0:ℝ) 1) :=
      (MeasureTheory.Measure.restrict_pi_pi (fun _ : SourceCoord d => (volume : Measure ℝ))
        (fun _ => Icc (0:ℝ) 1)).symm
    rw [h]
    exact hc.continuousOn.integrableOn_compact (isCompact_univ_pi fun _ => isCompact_Icc)
  have hn (x) : 0 ≤ Align.err C x := Align.sq_nn _
  have hnR : (∑ i, (d i:ℝ)) = Align.size (SourceCoord d) := (align_size (d := d)).symm
  unfold normalizedMSE Align.mse
  rw [← unflatten_preserving.map_eq,lintegral_map (measurable_normalizedSquareError G f hL)
    unflatten_preserving.measurable]
  have he (x : Align.Vec (SourceCoord d)) : normalizedSquareError G f (unflatten x) =
      ((∑ i, d i : ℕ):ℝ≥0∞)⁻¹ * ENNReal.ofReal (Align.err C x) := by
    unfold normalizedSquareError
    exact congrArg (fun z => ((∑ i, d i : ℕ):ℝ≥0∞)⁻¹*z) (demandSum S e f x)
  simp_rw [he]
  have hmeas : Measurable (fun x => ENNReal.ofReal (Align.err C x)) :=
    ENNReal.measurable_ofReal.comp hc.measurable
  rw [lintegral_const_mul _ hmeas,
    ← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hn)]
  rw [ENNReal.ofReal_div_of_pos hd,ENNReal.div_eq_inv_mul,← hnR,← Nat.cast_sum,ENNReal.ofReal_natCast]

#print axioms Network.Source.align_mse
end Network.Source
