import Network.FormatRunLimit
import Network.FormatWeakLimit

namespace Network

open Set Filter MeasureTheory
open scoped _root_.Topology

variable {s n : ℕ} (G : Topology s n) {d : Fin s → ℕ} {b : Fin n → ℕ}
  (L : SourceLayout G)

noncomputable def formatGraphResidual (f : Analog G d b)
    (z : (i : Fin s) → FormatGraphSpace (d := d) (b := b) G L i) (v : Fin n) :
    Block (outputDim G d b v) := by
  classical
  exact if h : ∃ i, G.demand v = some i then
    formatGraphRun G L f z v - wanted G h.choose_spec (fun j => (z j).1) else 0

private theorem format_graph_residual_none (f : Analog G d b)
    (z : (i : Fin s) → FormatGraphSpace (d := d) (b := b) G L i) (v : Fin n)
    (h : G.demand v = none) : formatGraphResidual G L f z v = 0 := by
  classical
  have he : ¬ ∃ i, G.demand v = some i := by simp [h]
  exact dite_eq_right he

private theorem format_graph_residual_some (f : Analog G d b)
    (z : (i : Fin s) → FormatGraphSpace (d := d) (b := b) G L i) (v : Fin n)
    {i : Fin s} (h : G.demand v = some i) :
    formatGraphResidual G L f z v = formatGraphRun G L f z v - wanted G h (fun j => (z j).1) := by
  classical
  have he : ∃ i, G.demand v = some i := ⟨i,h⟩
  unfold formatGraphResidual
  rw [dite_eq_left he]
  have hi := Option.some.inj (he.choose_spec.symm.trans h)
  subst i
  rfl

noncomputable def formatGraphLoss (f : Analog G d b)
    (z : (i : Fin s) → FormatGraphSpace (d := d) (b := b) G L i) : ℝ :=
  ∑ v, ‖formatGraphResidual G L f z v‖^2

theorem format_graph_loss_zero_iff (f : Analog G d b)
    (z : (i : Fin s) → FormatGraphSpace (d := d) (b := b) G L i) :
    formatGraphLoss G L f z = 0 ↔ z ∈ formatRelation G L f := by
  unfold formatGraphLoss
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun v _ => sq_nonneg ‖formatGraphResidual G L f z v‖)]
  simp only [Finset.mem_univ, true_implies, pow_eq_zero_iff (by decide : 2 ≠ 0), norm_eq_zero]
  change (∀ v, formatGraphResidual G L f z v = 0) ↔
    ∀ v i (h : G.demand v = some i), _ = wanted G h (fun j => (z j).1)
  simp only [formatGraphRun_eq]
  constructor
  · intro h v i hi
    have hv := h v
    rw [format_graph_residual_some G L f z v hi] at hv
    exact sub_eq_zero.mp hv
  · intro h v
    cases he : G.demand v with
    | none => exact format_graph_residual_none G L f z v he
    | some i => rw [format_graph_residual_some G L f z v he, h v i he, sub_self]

theorem format_graph_loss_uniform (f : Analog G d b) (F : ℕ → Analog G d b)
    (Z : Set ((i : Fin s) → FormatGraphSpace (d := d) (b := b) G L i)) {C : ℝ} (hC : 0 ≤ C)
    (hF : ∀ k z, z ∈ Z → ∀ v, ‖formatGraphResidual G L (F k) z v‖ ≤ C)
    (hf : ∀ z, z ∈ Z → ∀ v, ‖formatGraphResidual G L f z v‖ ≤ C)
    (hU : ∀ v ε, 0 < ε → ∀ᶠ k in atTop, ∀ z ∈ Z,
      dist (formatGraphRun G L (F k) z v) (formatGraphRun G L f z v) ≤ ε) :
    TendstoUniformlyOn (fun k => formatGraphLoss G L (F k)) (formatGraphLoss G L f) atTop Z := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  let δ := ε / (2*((n:ℝ)+1)*(2*C+1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  filter_upwards [Filter.eventually_all.mpr (fun v => hU v δ hδ)] with k hu
  intro z hz
  have hres (v : Fin n) : ‖formatGraphResidual G L (F k) z v - formatGraphResidual G L f z v‖ ≤ δ := by
    cases he : G.demand v with
    | none => simpa only [format_graph_residual_none G L _ z v he, sub_self, norm_zero] using hδ.le
    | some i => simpa only [format_graph_residual_some G L _ z v he,sub_sub_sub_cancel_right,dist_eq_norm] using hu v z hz
  have hsq (v : Fin n) : (|‖formatGraphResidual G L f z v‖^2 - ‖formatGraphResidual G L (F k) z v‖^2| : ℝ) ≤ δ*(2*C) := by
    let a := ‖formatGraphResidual G L (F k) z v‖
    let b := ‖formatGraphResidual G L f z v‖
    change |b^2-a^2| ≤ _
    rw [abs_sub_comm, show a^2-b^2 = (a-b)*(a+b) by ring, abs_mul,
      abs_of_nonneg (show 0 ≤ a+b by dsimp [a,b]; positivity)]
    exact mul_le_mul ((abs_norm_sub_norm_le _ _).trans (hres v))
      (by linarith only [show a ≤ C from hF k z hz v,show b ≤ C from hf z hz v])
      (by dsimp [a,b]; positivity) hδ.le
  rw [Real.dist_eq]
  unfold formatGraphLoss
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ v : Fin n, (δ*(2*C)) := (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun v _ => hsq v)
    _ < ε := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      dsimp [δ]
      have hD : 0 < 2*((n:ℝ)+1)*(2*C+1) := by positivity
      rw [mul_comm ((n:ℝ)), mul_assoc, div_mul_eq_mul_div]
      apply (div_lt_iff₀ hD).mpr
      have hn : (0:ℝ) ≤ n := Nat.cast_nonneg _
      nlinarith only [mul_nonneg hε.le hn, mul_nonneg hε.le hC,
        mul_nonneg (mul_nonneg hε.le hn) hC, hε]

/-- Once compactness supplies the limiting downstream maps and independent
    graph law, the actual zero-residual limit forces a same-width diagram.
    The law can be randomized conditional on each raw input. -/
theorem format_box_limit_feasible {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    (f : Analog G d b) (F : ℕ → Analog G d b)
    (T : FormatCellTheory (FormatGraphSpace (d := d) (b := b) G L))
    (P : FormatProjectionTheory G L f T)
    (embed : X → (i : Fin s) → FormatGraphSpace (d := d) (b := b) G L i)
    (hem : Measurable embed) (μ : ℕ → ProbabilityMeasure X) (ν : ProbabilityMeasure X)
    (hν : Tendsto μ atTop (𝓝 ν))
    (νi : (i : Fin s) → Measure (FormatGraphSpace (d := d) (b := b) G L i))
    [∀ i, IsProbabilityMeasure (νi i)]
    (hprod : (ν : Measure X).map embed = Measure.pi νi)
    (hraw : ∀ i A, P.rawSmall i A → (νi i).map Prod.fst Aᶜ ≠ 0)
    (hc : ∀ k, Continuous (fun x => formatGraphLoss G L (F k) (embed x)))
    (hc' : Continuous (fun x => formatGraphLoss G L f (embed x)))
    (hU : TendstoUniformly (fun k x => formatGraphLoss G L (F k) (embed x))
      (fun x => formatGraphLoss G L f (embed x)) atTop)
    (hE : Tendsto (fun k => ∫ x, formatGraphLoss G L (F k) (embed x) ∂(μ k : Measure X)) atTop (𝓝 0)) :
    ∃ g : Linear G d b, Exact G univ (fun v => g v) := by
  have hzero := format_weak_limit_residual μ ν hν _ _ hc hc' hU
    (fun x => Finset.sum_nonneg fun _ _ => sq_nonneg _) hE
  apply format_tame_ae_graph G L f T P νi hraw
  rw [← hprod, Measure.map_apply hem (T.fibers.productMeasurable P.relation).compl]
  apply ae_iff.mp
  exact hzero.mono fun x hz => (format_graph_loss_zero_iff G L f (embed x)).mp hz

#print axioms Network.format_box_limit_feasible
#print axioms Network.format_graph_loss_uniform

end Network
