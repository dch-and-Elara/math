import Network.SourceDyadicCoupling
import Network.SourceMixture
import Mathlib.Probability.Independence.InfinitePi

namespace Network.Cantor
open ProbabilityTheory MeasureTheory Set Filter
open scoped ENNReal _root_.Topology

private noncomputable abbrev π : Measure Bits := Measure.infinitePi (fun _ : ℕ => fair)
private noncomputable abbrev U := fairLaw (1/2)

private theorem dyadic_head_tail :
    π.map (fun x : Bits => (x 0,point (1/2) (tail x))) = fair.prod U := by
  let A : Set ℕ := {0}
  let B : Set ℕ := {i | 1 ≤ i}
  have hdis : Disjoint A B := disjoint_left.mpr fun i hi (hj : 1 ≤ i) => by
    change i = 0 at hi
    omega
  have hre := iIndepFun.indepFun_set A B hdis
    (iIndepFun_infinitePi (P := fun _ : ℕ => fair) (X := fun _ (x : Fin 2) => x) fun _ => measurable_id)
    (fun i => measurable_pi_apply i)
  let q (x : (i : B) → Fin 2) : Bits := fun i => x ⟨i+1, Nat.succ_le_succ (Nat.zero_le i)⟩
  have hq : Measurable q := measurable_pi_iff.mpr fun _ => measurable_pi_apply _
  have hp := (continuous_point (by norm_num : 0 < (1:ℝ)/2) (by norm_num)).measurable
  have hh : Measurable tail := measurable_pi_iff.mpr fun i => measurable_pi_apply (i+1)
  have hi : IndepFun (fun x : Bits => x 0) (fun x : Bits => point (1/2) (tail x)) π := by
    exact hre.comp (measurable_pi_apply (⟨0,rfl⟩ : A)) (hp.comp hq)
  have h := hi.map_prod_eq_prod_map_map (measurable_pi_apply 0).aemeasurable (hp.comp hh).aemeasurable
  rw [show π.map (fun x : Bits => (x 0,point (1/2) (tail x))) =
      (π.map fun x : Bits => x 0).prod (π.map (fun x => point (1/2) (tail x))) from h]
  have he : π.map (fun x : Bits => x 0) = fair := (measurePreserving_eval_infinitePi (fun _ : ℕ => fair) 0).map_eq
  rw [he]
  congr 1
  change π.map (point (1/2) ∘ tail) = _
  rw [← Measure.map_map hp hh]
  change (π.map (fun x : Bits => fun i : ℕ => x (i+1))).map (point (1/2)) = U
  rw [Measure.map_infinitePi_infinitePi_of_inj (fun i j e => Nat.add_right_cancel e)]
  rfl

private theorem dyadic_cdf (t : ℝ) :
    U (Iic t) = (2:ℝ≥0∞)⁻¹ * U (Iic (2*t)) + (2:ℝ≥0∞)⁻¹ * U (Iic (2*t-1)) := by
  let A := ({0} : Set (Fin 2)) ×ˢ (Iic (2*t))
  let B := ({1} : Set (Fin 2)) ×ˢ (Iic (2*t-1))
  let F (p : Fin 2 × ℝ) := ((p.1:ℝ)+p.2)/2
  have hF : Measurable F := ((measurable_of_countable (fun i : Fin 2 => (i:ℝ))).comp
    measurable_fst |>.add measurable_snd).div_const _
  have he : F ⁻¹' Iic t = A ∪ B := by
    ext p
    change F p ≤ t ↔ _
    obtain ⟨i,u⟩ := p
    fin_cases i
    · change ((0:ℝ)+u)/2 ≤ t ↔ (0,u) ∈ A ∪ B
      simp only [A,B,mem_union,mem_prod,mem_singleton_iff,mem_Iic,true_and,
        show (0:Fin 2) ≠ 1 by decide,false_and,or_false]
      constructor <;> intro h <;> linarith
    · change ((1:ℝ)+u)/2 ≤ t ↔ (1,u) ∈ A ∪ B
      simp only [A,B,mem_union,mem_prod,mem_singleton_iff,mem_Iic,true_and,
        show (1:Fin 2) ≠ 0 by decide,false_and,false_or]
      constructor <;> intro h <;> linarith
  have hdis : Disjoint A B := disjoint_left.mpr fun p hp hq => by
    have h0 : p.1 = 0 := hp.1
    have h1 : p.1 = 1 := hq.1
    exact (by decide : (0:Fin 2) ≠ 1) (h0.symm.trans h1)
  have hstep : point (1/2) = F ∘ (fun x : Bits => (x 0,point (1/2) (tail x))) := by
    funext x
    rw [point_step (by norm_num : 0 < (1:ℝ)/2) (by norm_num)]
    change _ = _ / 2
    ring
  change π.map (point (1/2)) (Iic t) = _
  rw [hstep,← Measure.map_map hF ((measurable_pi_apply 0).prodMk
    ((continuous_point (by norm_num) (by norm_num)).measurable.comp
      (measurable_pi_iff.mpr fun i => measurable_pi_apply (i+1)))),dyadic_head_tail,
    Measure.map_apply hF measurableSet_Iic,he,measure_union hdis
      ((measurableSet_singleton _).prod measurableSet_Iic),Measure.prod_prod,Measure.prod_prod,fair_mass,fair_mass]

private theorem dyadic_cdf_real (t : ℝ) :
    U.real (Iic t) = (U.real (Iic (2*t)) + U.real (Iic (2*t-1)))/2 := by
  rw [measureReal_def,dyadic_cdf,ENNReal.toReal_add (by finiteness) (by finiteness)]
  simp only [ENNReal.toReal_mul,ENNReal.toReal_inv,ENNReal.toReal_ofNat,measureReal_def]
  ring

theorem dyadic_eq_interval : fairLaw (1/2) = Source.intervalUniform 0 1 := by
  let f (t : ℝ) := U.real (Iic t)
  have hbound (t : ℝ) : 0 ≤ f t ∧ f t ≤ 1 := by
    refine ⟨ENNReal.toReal_nonneg,?_⟩
    simpa [f,measureReal_def] using
      (ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := U) (s := Iic t)))
  have hs : ∀ᵐ y ∂U, y ∈ Icc (0:ℝ) 1 := by
    change ∀ᵐ y ∂π.map (point (1/2)), y ∈ Icc (0:ℝ) 1
    rw [ae_map_iff (p := fun y => y ∈ Icc (0:ℝ) 1)
      (continuous_point (by norm_num) (by norm_num)).measurable.aemeasurable measurableSet_Icc]
    exact Eventually.of_forall (point_bounds (by norm_num) (by norm_num))
  have hlo (t : ℝ) (ht : t < 0) : f t = 0 := by
    have h : U (Iic t) = 0 := measure_mono_null (t := (Icc (0:ℝ) 1)ᶜ)
      (fun y hy hy' => ht.not_ge (hy'.1.trans hy)) (mem_ae_iff.mp hs)
    simp [f,measureReal_def,h]
  have hhi (t : ℝ) (ht : 1 ≤ t) : f t = 1 := by
    have h : U (Iic t) = 1 := mem_ae_iff_prob_eq_one measurableSet_Iic |>.mp
      (hs.mono fun _ hy => hy.2.trans ht)
    simp [f,measureReal_def,h]
  have hself (t : ℝ) : f t = (f (2*t)+f (2*t-1))/2 := dyadic_cdf_real t
  have hall (n : ℕ) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : |f t - t| ≤ (1/2:ℝ)^n := by
    induction n generalizing t with
    | zero => rw [pow_zero,abs_le]; constructor <;> linarith [ht.1,ht.2,(hbound t).1,(hbound t).2]
    | succ n ih =>
      rw [hself,pow_succ]
      by_cases h : t < 1/2
      · rw [hlo (2*t-1) (by linarith),add_zero,show f (2*t)/2-t = (f (2*t)-2*t)*(1/2) by ring,
          abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
        exact mul_le_mul_of_nonneg_right (ih _ ⟨by linarith [ht.1],by linarith⟩) (by norm_num)
      · rw [hhi _ (by linarith),show (1+f (2*t-1))/2-t = (f (2*t-1)-(2*t-1))*(1/2) by ring,
          abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
        exact mul_le_mul_of_nonneg_right (ih _ ⟨by linarith,by linarith [ht.2]⟩) (by norm_num)
  have hin (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : f t = t := by
    have hh := ge_of_tendsto (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num)) (Eventually.of_forall fun n => hall n t ht)
    exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hh (abs_nonneg _)))
  apply Measure.ext_of_Iic
  intro t
  have he : Source.intervalUniform 0 1 = volume.restrict (Icc (0:ℝ) 1) := by
    simp [Source.intervalUniform,Real.volume_Icc]
  rw [he,Measure.restrict_apply measurableSet_Iic]
  by_cases ht : t < 0
  · have hz : Iic t ∩ Icc (0:ℝ) 1 = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx =>
      ht.not_ge (hx.2.1.trans hx.1)
    rw [hz,measure_empty,← ENNReal.ofReal_toReal (measure_ne_top U _)]
    change ENNReal.ofReal (f t) = 0
    rw [hlo _ ht,ENNReal.ofReal_zero]
  by_cases ht' : 1 ≤ t
  · have hset : Iic t ∩ Icc (0:ℝ) 1 = Icc (0:ℝ) 1 := inter_eq_right.mpr fun _ hx => hx.2.trans ht'
    rw [hset,Real.volume_Icc,sub_zero,ENNReal.ofReal_one,← ENNReal.ofReal_toReal (measure_ne_top U _)]
    change ENNReal.ofReal (f t) = 1
    rw [hhi _ ht',ENNReal.ofReal_one]
  · have hset : Iic t ∩ Icc (0:ℝ) 1 = Icc (0:ℝ) t := by
      ext x
      exact ⟨fun h => ⟨h.2.1,h.1⟩,fun h => ⟨h.2,h.1,h.2.trans (le_of_not_ge ht')⟩⟩
    rw [hset,Real.volume_Icc,sub_zero,← ENNReal.ofReal_toReal (measure_ne_top U _)]
    change ENNReal.ofReal (f t) = ENNReal.ofReal t
    rw [hin _ ⟨le_of_not_gt ht,le_of_not_ge ht'⟩]

#print axioms Network.Cantor.dyadic_eq_interval
end Network.Cantor
