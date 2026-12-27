import Network.ZeroInfoRoutes
import Mathlib.Probability.Moments.Variance

namespace Network

open Set Filter MeasureTheory ProbabilityTheory
open scoped _root_.Topology ENNReal

section Scalar
variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

theorem scalar_memLp_of_interval {l u : ℝ} (hμ : μ (Icc l u)ᶜ = 0) :
    MemLp (id : ℝ → ℝ) 2 μ := by
  apply MemLp.of_bound measurable_id.aestronglyMeasurable (max |l| |u|)
  have h : ∀ᵐ x ∂μ, x ∈ Icc l u := by rwa [ae_iff]
  filter_upwards [h] with x hx
  rw [id_eq,Real.norm_eq_abs,abs_le]
  exact ⟨(neg_le_neg (le_max_left _ _)).trans ((neg_abs_le l).trans hx.1),
    hx.2.trans ((le_abs_self u).trans (le_max_right _ _))⟩

theorem scalar_variance_pos (hL : MemLp (id : ℝ → ℝ) 2 μ)
    (hμ : ¬ ∃ a, μ = Measure.dirac a) : 0 < variance id μ := by
  by_contra! h
  have hzero := le_antisymm h (variance_nonneg id μ)
  let a : ℝ := ∫ x, x ∂μ
  have ha : ∀ᵐ x ∂μ, x = a := ae_eq_integral_of_variance_eq_zero hL hzero
  have hm : μ {a} = 1 := (mem_ae_iff_prob_eq_one (measurableSet_singleton a)).mp ha
  have he : ∀ᵐ x ∂μ, x ∈ ({a} : Finset ℝ) := by simpa using ha
  exact hμ ⟨a,by simpa [hm] using Measure.ae_mem_finset_iff.mp he⟩

theorem scalar_variance_le_loss (hL : MemLp (id : ℝ → ℝ) 2 μ) (a : ℝ) :
    ENNReal.ofReal (variance id μ) ≤ ∫⁻ x, ENNReal.ofReal ((a-x)^2) ∂μ := by
  let X (x : ℝ) := a-x
  have hX : Measurable X := measurable_const.sub measurable_id
  have h := variance_le_expectation_sq (μ := μ) hX.aestronglyMeasurable
  have hv : variance X μ = variance id μ := variance_const_sub measurable_id.aestronglyMeasurable a
  rw [hv] at h
  apply (ENNReal.ofReal_le_ofReal h).trans
  have hM : MemLp X 2 μ := (memLp_const a).sub hL
  exact le_of_eq (ofReal_integral_eq_lintegral_ofReal
    ((memLp_two_iff_integrable_sq hX.aestronglyMeasurable).mp hM)
    (Eventually.of_forall (fun x => sq_nonneg (X x))))

end Scalar

section Coordinate
variable {s n : ℕ} {G : Topology s n} {d : Fin s → ℕ} {b : Fin n → ℕ}
  (f : Analog G d b) (hf : ∀ v, Measurable (f v))
  {μ : Measure ℝ} [IsProbabilityMeasure μ]

include hf in
private theorem coord_loss_measurable (v : Fin n) (k : Fin (outputDim G d b v))
    (i : Fin s) (j : Fin (d i)) :
    Measurable (fun x => ENNReal.ofReal ((run G f x v k-x i j)^2)) :=
  ((((measurable_pi_apply k).comp (format_run_measurable f hf v)).sub
    ((measurable_pi_apply j).comp (measurable_pi_apply i))).pow_const 2).ennreal_ofReal

include hf in
/-- At an unreachable terminal, condition on every other source and
integrate over the independent requested source. -/
theorem unreachable_coordinate_loss (hL : MemLp (id : ℝ → ℝ) 2 μ) (i : Fin s) (v : Fin n) (h : ¬RawReach G i v)
    (j : Fin (d i)) (k : Fin (outputDim G d b v)) :
    ENNReal.ofReal (variance id μ) ≤
      ∫⁻ x, ENNReal.ofReal ((run G f x v k-x i j)^2) ∂iidSource μ d := by
  cases s with
  | zero => exact Fin.elim0 i
  | succ s =>
    let M (a : Fin (s+1)) := Measure.pi (fun _ : Fin (d a) => μ)
    let e := (MeasurableEquiv.piFinSuccAbove (fun a => Block (d a)) i).symm
    let loss (x : Source d) := ENNReal.ofReal ((run G f x v k - x i j)^2)
    change _ ≤ ∫⁻ x, loss x ∂Measure.pi M
    rw [(measurePreserving_piFinSuccAbove M i).symm.lintegral_map_equiv loss]
    have hm : Measurable (fun z => loss (e z)) := (coord_loss_measurable f hf v k i j).comp e.measurable
    rw [lintegral_prod_symm _ hm.aemeasurable]
    calc
      _ = ∫⁻ w, ENNReal.ofReal (variance id μ) ∂Measure.pi (fun a => M (i.succAbove a)) := by simp
      _ ≤ _ := by
        apply lintegral_mono
        intro w
        let a := run G f (i.insertNth 0 w) v k
        have hl (z : Block (d i)) : loss (e (z,w)) = ENNReal.ofReal ((a-z j)^2) := by
          have he : e (z,w) = i.insertNth z w := rfl
          have er : run G f (i.insertNth z w) v = run G f (i.insertNth 0 w) v := by
            apply run_eq_of_agree_reachable
            intro p hp
            have hn : p ≠ i := fun eq => h (eq ▸ hp)
            obtain ⟨t,rfl⟩ := Fin.exists_succAbove_eq hn
            simp only [Fin.insertNth_apply_succAbove]
          simp only [loss,he,er,Fin.insertNth_apply_same,a]
        simp_rw [hl]
        rw [(measurePreserving_eval (fun _ : Fin (d i) => μ) j).lintegral_comp
          (show Measurable (fun x : ℝ => ENNReal.ofReal ((a-x)^2)) by fun_prop)]
        exact scalar_variance_le_loss hL a

include hf in
theorem unreachable_block_loss (hL : MemLp (id : ℝ → ℝ) 2 μ) (i : Fin s) (v : Fin n) (hv : G.demand v = some i)
    (h : ¬RawReach G i v) (hd : 0 < ∑ a, d a) :
    ENNReal.ofReal ((d i : ℝ) / ((∑ a, d a : ℕ) : ℝ)) *
      ENNReal.ofReal (variance id μ) ≤ normalizedMSE G μ f := by
  let w : DemandGate G := ⟨v,by simp [hv]⟩
  have he : demandGroup G w = i := Option.some.inj ((demandGroup_spec G w).symm.trans hv)
  let loss (k : Fin (outputDim G d b w)) (x : Source d) :=
    ENNReal.ofReal ((run G f x w k - wanted G (demandGroup_spec G w) x k)^2)
  have hdim : outputDim G d b w = d i := by simp [outputDim,w,hv]
  have hl (k : Fin (outputDim G d b w)) : Measurable (loss k) := by
    exact coord_loss_measurable f hf w k (demandGroup G w) (Fin.cast (by
      simp [outputDim,demandGroup_spec G w]) k)
  have hs (k : Fin (outputDim G d b w)) :
      ENNReal.ofReal (variance id μ) ≤ ∫⁻ x, loss k x ∂iidSource μ d := by
    have h' : ¬ RawReach G (demandGroup G w) w := by rw [he]; exact h
    exact unreachable_coordinate_loss f hf hL _ _ h' (Fin.cast (by simp [outputDim,demandGroup_spec G w]) k) k
  rw [normalizedMSE,ENNReal.ofReal_div_of_pos (Nat.cast_pos.mpr hd),ENNReal.ofReal_natCast,
    ENNReal.ofReal_natCast,div_eq_mul_inv]
  calc
    _ = (↑(∑ a, d a) : ℝ≥0∞)⁻¹ *
        ∑ _ : Fin (outputDim G d b w), ENNReal.ofReal (variance id μ) := by
      simp [hdim,nsmul_eq_mul,mul_left_comm,mul_comm,mul_assoc]
    _ ≤ (↑(∑ a, d a) : ℝ≥0∞)⁻¹ * ∫⁻ x, (∑ k, loss k x) ∂iidSource μ d := by
      rw [lintegral_finsetSum _ (fun k _ => hl k)]
      gcongr
      exact hs _
    _ = ∫⁻ x, (↑(∑ a, d a) : ℝ≥0∞)⁻¹ * (∑ k, loss k x) ∂iidSource μ d :=
      (lintegral_const_mul _ (Finset.measurable_sum _ (fun k _ => hl k))).symm
    _ ≤ _ := lintegral_mono fun x => mul_le_mul' le_rfl (Finset.single_le_sum
      (f := fun w : DemandGate G => ∑ k, ENNReal.ofReal ((run G f x w k -
        wanted G (demandGroup_spec G w) x k)^2)) (fun _ _ => zero_le) (Finset.mem_univ w))

end Coordinate

#print axioms Network.unreachable_block_loss

end Network
