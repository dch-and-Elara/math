import Network.SourceFair
import Network.SourceCoupling

namespace Network.Cantor
open Set Filter MeasureTheory
open scoped _root_.Topology

/-- Compare the same fair digit realization at two contractions. -/
theorem point_contraction {r s : ℝ} (hr : 0 < r) (hr' : r < 1)
    (hs : 0 < s) (hs' : s < 1) (x : Bits) :
    dist (point r x) (point s x) ≤ |r-s| / (1-r) := by
  let f (y : Bits) := dist (point r y) (point s y)
  have hc : Continuous f := (continuous_point hr hr').dist (continuous_point hs hs')
  obtain ⟨y,_,hy⟩ := isCompact_univ.exists_isMaxOn (univ_nonempty (α := Bits)) hc.continuousOn
  have hyt : f (tail y) ≤ f y := hy (mem_univ _)
  have hxy : f x ≤ f y := hy (mem_univ _)
  have hstep : f y ≤ r * f (tail y) + |r-s| := by
    have hb : (y 0 : ℝ) ≤ 1 := by exact_mod_cast (show (y 0).val ≤ 1 by omega)
    have hb' : 0 ≤ (y 0 : ℝ) := Nat.cast_nonneg _
    have ht := point_bounds hs hs' (tail y)
    unfold f
    rw [Real.dist_eq,point_step hr hr' y,point_step hs hs' y,Real.dist_eq]
    rw [show (1-r)*(y 0 : ℝ) + r*point r (tail y) - ((1-s)*(y 0 : ℝ) + s*point s (tail y)) =
      r*(point r (tail y) - point s (tail y)) + (r-s)*(point s (tail y) - (y 0 : ℝ)) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_pos hr]
    refine add_le_add (le_refl _) ?_
    simpa using mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩ :
      |point s (tail y) - (y 0 : ℝ)| ≤ 1) (abs_nonneg (r-s))
  apply hxy.trans
  apply (le_div_iff₀ (sub_pos.mpr hr')).mpr
  linarith [hstep.trans (add_le_add (mul_le_mul_of_nonneg_left hyt hr.le) (le_refl |r-s|))]

theorem point_dyadic_bound {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1/2) (x : Bits) :
    dist (point r x) (point (1/2) x) ≤ 2*(1/2-r) := by
  refine (point_contraction hr (by linarith) (by norm_num) (by norm_num) x).trans ?_
  rw [abs_of_nonpos (sub_nonpos.mpr hr'),div_le_iff₀ (by linarith : 0 < 1-r)]
  nlinarith [mul_nonneg (sub_nonneg.mpr hr') (sub_nonneg.mpr hr')]

theorem fair_point_preserving {r : ℝ} (hr : 0 < r) (hr' : r < 1) :
    MeasurePreserving (point r) (Measure.infinitePi (fun _ : ℕ => fair)) (fairLaw r) :=
  ⟨(continuous_point hr hr').measurable,rfl⟩

instance dyadic_prob : IsProbabilityMeasure (fairLaw (1/2)) := by
  constructor
  rw [fairLaw,law,Measure.map_apply (continuous_point (by norm_num : 0 < (1:ℝ)/2)
    (by norm_num)).measurable MeasurableSet.univ]
  simp

/-- Perturbing the Cantor contraction only incurs a quadratic error term,
    uniformly in block widths, on the actual finite DAG. -/
theorem dyadic_mse {s n : ℕ} (G : Topology s n) {r : ℝ} (hr : 0 < r) (hr' : r < 1/2)
    {d : Fin s → ℕ} {b : Fin n → ℕ} {L : Fin n → NNReal} {g : Analog G d b} (hg : Gains G L g) :
    normalizedMSE G (fairLaw (1/2)) g ≤ 2*normalizedMSE G (fairLaw r) g +
      2*(Fintype.card (DemandGate G) : ENNReal)*
        ENNReal.ofReal ((Source.errorGain G L*(2*(1/2-r)))^2) := by
  let _ : IsProbabilityMeasure (fairLaw r) := probability hr hr' (fun _ => fair)
  exact Source.coupled_mse G (fair_point_preserving hr (by linarith))
    (fair_point_preserving (by norm_num) (by norm_num)) hg (by linarith) (point_dyadic_bound hr hr'.le)

#print axioms Network.Cantor.dyadic_mse
end Network.Cantor
