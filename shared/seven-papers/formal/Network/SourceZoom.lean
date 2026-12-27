import Network.SourceSelection
import Network.DigitLift

namespace Network.Source
open MeasureTheory Filter
open scoped _root_.Topology ENNReal
variable {s n : ℕ} (G : Topology s n) {d : Fin s → ℕ} {b : Fin n → ℕ}

noncomputable def offset (a : Source d) : Values d b G :=
  fun v => if h : G.demand v = none then 0
    else wanted G (Classical.choose_spec (Option.ne_none_iff_exists'.mp h)) a

theorem offset_demand (a : Source d) {v : Fin n} {i : Fin s} (h : G.demand v = some i) :
    offset G (b := b) a v = wanted G h a := by
  unfold offset
  rw [dite_eq_right (by simp [h] : G.demand v ≠ none)]
  exact wanted_unique G _ h a

noncomputable def recenter (f : Analog G d b) (a : Source d) (r : ℝ) : Analog G d b :=
  fun v p => r⁻¹ • (f v (ports G v a (offset G (b := b) a) + r • p) - offset G (b := b) a v)

theorem recenter_gains (f : Analog G d b) (a : Source d) {r : ℝ} (hr : 0 < r)
    {L : Fin n → NNReal} (hL : Gains G L f) : Gains G L (recenter G f a r) := by
  intro v
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [recenter, dist_smul₀, Real.norm_eq_abs, abs_inv, abs_of_pos hr, dist_sub_right]
  have h := (hL v).dist_le_mul (ports G v a (offset G (b := b) a) + r • x)
    (ports G v a (offset G (b := b) a) + r • y)
  rw [dist_add_left, dist_smul₀, Real.norm_eq_abs, abs_of_pos hr] at h
  calc
    _ ≤ r⁻¹ * ((L v : ℝ) * (r * dist x y)) :=
      mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hr.le)
    _ = _ := by field_simp

theorem run_recenter (f : Analog G d b) (a : Source d) {r : ℝ} (hr : r ≠ 0)
    (x : Source d) (v : Fin n) :
    run G (recenter G f a r) x v =
      r⁻¹ • (run G f (a + r • x) v - offset G (b := b) a v) := by
  apply run_unique
  intro w
  unfold recenter
  congr 2
  rw [run_ports G f (a + r • x) w]
  congr 1
  apply Prod.ext
  · rfl
  · funext j
    change run G f (a + r • x) j =
      offset G (b := b) a j + r • (r⁻¹ • (run G f (a + r • x) j - offset G (b := b) a j))
    rw [smul_smul, mul_inv_cancel₀ hr, one_smul, add_sub_cancel]

theorem recenter_error (f : Analog G d b) (a : Source d) {r : ℝ} (hr : r ≠ 0) (x : Source d) :
    normalizedSquareError G (recenter G f a r) x =
      ENNReal.ofReal (r⁻¹ ^ 2) * normalizedSquareError G f (a+r • x) := by
  unfold normalizedSquareError
  rw [mul_left_comm (ENNReal.ofReal _)]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [run_recenter G f a hr,offset_demand G a (demandGroup_spec G v),
    ← ENNReal.ofReal_mul (sq_nonneg _),← mul_pow]
  congr 2
  simp only [wanted,Pi.smul_apply,Pi.sub_apply,Pi.add_apply,smul_eq_mul]
  field_simp
  ring

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

theorem select_iid {r : ℝ} (h : Selects μ ν (fun z x => z + r*x)) :
    Selects (iidSource μ d) (iidSource ν d) (fun z x => z + r • x) := by
  apply select_pi (X := fun i => Block (d i)) _ _ (fun _ z x => z + r • x)
    (fun _ _ => by fun_prop)
  intro i
  exact select_pi (X := fun _ : Fin (d i) => ℝ) (fun _ => μ) (fun _ => ν)
    (fun _ z x => z + r*x) (fun _ _ => by fun_prop) (fun _ => h)

theorem zoom_finite {r : ℝ} (hr : 0 < r) (h : Selects μ ν (fun z x => z + r*x))
    {f : Analog G d b} {L : Fin n → NNReal} (hL : Gains G L f) :
    ∃ F : Analog G d b, Gains G L F ∧
      normalizedMSE G ν F ≤ ENNReal.ofReal (r⁻¹ ^ 2) * normalizedMSE G μ f := by
  have hm := measurable_normalizedSquareError G f hL
  obtain ⟨z,hz⟩ := select_iid (d := d) h _ hm
  refine ⟨recenter G f z r,recenter_gains G f _ hr hL,?_⟩
  unfold normalizedMSE
  simp_rw [recenter_error G f z hr.ne']
  have hg : Measurable (fun x : Source d => normalizedSquareError G f (z + r • x)) :=
    hm.comp (show Measurable (fun x : Source d => z + r • x) by fun_prop)
  rw [lintegral_const_mul _ hg]
  exact mul_le_mul_right hz _

/-- A common affine zoom with independent additive offsets transfers any
    bounded-gain robust sequence on the original DAG, at unchanged widths. -/
theorem zoom_region {r : ℝ} (hr : 0 < r) (h : Selects μ ν (fun z x => z + r*x)) :
    RobustRegion G μ ⊆ RobustRegion G ν := by
  apply closure_mono
  rintro _ ⟨d,b,N,L,f,hN,ht,hL,he,hu⟩
  choose F hG hE using fun j => zoom_finite G hr h (hL j)
  have hh := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (r⁻¹ ^ 2)) he
    (Or.inr ENNReal.ofReal_ne_top)
  rw [mul_zero] at hh
  exact ⟨d,b,N,L,F,hN,ht,hG,tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds hh (fun _ => zero_le) hE,hu⟩

#print axioms Network.Source.zoom_finite
#print axioms Network.Source.zoom_region
end Network.Source
