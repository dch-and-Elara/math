import Network.FormatPureRegion
import Network.FormatRadix
import Network.OuterDiagram

namespace Network

open Set Filter MeasureTheory
open scoped _root_.Topology NNReal ENNReal

variable {s n : ℕ} {G : Topology s n} {d : Fin s → ℕ} {b : Fin n → ℕ}

/-- Pure-source local maps with the same bound and gains across a block sequence. -/
def FormatPureAdmissible (P : FormatPureSources G) (R : ℝ) (L : Fin n → NNReal)
    (f : Analog G d b) : Prop :=
  (∀ v, P.source v → Measurable (f v) ∧ ∀ z, ‖f v z‖ ≤ R) ∧
  (∀ v, ¬ P.source v → LipschitzWith (L v) (f v))

def FormatPureRMSLimits (P : FormatPureSources G) (μ : Measure ℝ) : Set (Rate G) :=
  {u | ∃ (d : ℕ → Fin s → ℕ) (b : ℕ → Fin n → ℕ) (N : ℕ → ℝ) (R : ℝ)
      (L : Fin n → NNReal) (f : ∀ j, Analog G (d j) (b j)),
    0 ≤ R ∧ (∀ j, 0 < N j) ∧ Tendsto N atTop atTop ∧
    (∀ j, FormatPureAdmissible P R L (f j)) ∧
    Tendsto (fun j => normalizedMSE G μ (f j)) atTop (𝓝 0) ∧
    Tendsto (fun j => normalized G (d j) (b j) (N j)) atTop (𝓝 u)}

def FormatPureRMSRegion (P : FormatPureSources G) (μ : Measure ℝ) : Set (Rate G) :=
  closure (FormatPureRMSLimits P μ)

theorem format_run_measurable (f : Analog G d b) (hf : ∀ v, Measurable (f v)) (v : Fin n) :
    Measurable (fun x => run G f x v) := by
  rw [show (fun x => run G f x v) = (fun x => f v (ports G v x (run G f x))) from funext fun x =>
    run_ports G f x v]
  exact (hf v).comp ((Measurable.of_eval fun i => measurable_pi_apply i.val).prodMk
    (Measurable.of_eval fun w => format_run_measurable f hf w.val))
termination_by v.val
decreasing_by exact G.earlier v w w.property

theorem format_pure_loss_measurable (f : Analog G d b) (hf : ∀ v, Measurable (f v)) :
    Measurable (normalizedSquareError G f) := by
  apply Measurable.const_mul
  apply Finset.measurable_sum
  intro v _
  apply Finset.measurable_sum
  intro k _
  exact ((((measurable_pi_apply k).comp (format_run_measurable f hf v)).sub
    ((measurable_pi_apply k).comp
      (wantedLinear G (d := d) (b := b) (demandGroup_spec G v)).continuous.measurable)).pow_const
        2).ennreal_ofReal

theorem format_pure_all_measurable (P : FormatPureSources G) {R : ℝ} {L : Fin n → NNReal}
    (f : Analog G d b) (hf : FormatPureAdmissible P R L f) (v : Fin n) : Measurable (f v) := by
  by_cases hv : P.source v
  · exact (hf.1 v hv).1
  · exact (hf.2 v hv).continuous.measurable

/-- Realize prescribed downstream values on an accepted set while retaining
    the given Borel source maps on their complete domains. -/
theorem format_pure_realize_on (P : FormatPureSources G) (U : Set (Source d))
    (Y : Source d → Values d b G) (F : Analog G d b) {R : ℝ} (L : NNReal)
    (hF : ∀ v, P.source v → Measurable (F v) ∧ ∀ z, ‖F v z‖ ≤ R)
    (hFY : ∀ v, P.source v → ∀ x ∈ U, F v (ports G v x (Y x)) = Y x v)
    (hterm : ∀ x ∈ U, ∀ v : DemandGate G, ∀ k, Y x v k ∈ Icc (0:ℝ) 1)
    (hL : ∀ v, ¬ P.source v → ∀ x ∈ U, ∀ y ∈ U,
      dist (Y x v) (Y y v) ≤ (L:ℝ) * dist (ports G v x (Y x)) (ports G v y (Y y))) :
    ∃ f : Analog G d b, FormatPureAdmissible P R (fun _ => L) f ∧
      (∀ x ∈ U, run G f x = Y x) ∧
      ∀ x, ∀ v : DemandGate G, ∀ k, run G f x v k ∈ Icc (0:ℝ) 1 := by
  classical
  let X := {x : Source d // x ∈ U}
  let port (v : Fin n) (x : X) := ports G v x.val (Y x.val)
  let g (v : Fin n) (z : Inputs G (fun i => Block (d i))
      (fun w => Block (outputDim G d b w)) v) :=
    if h : z ∈ range (port v) then Y (Classical.choose h).val v else 0
  have hg (v : Fin n) (hv : ¬ P.source v) (x : X) : g v (port v x) = Y x.val v := by
    let h : port v x ∈ range (port v) := mem_range_self x
    have he : port v (Classical.choose h) = port v x := Classical.choose_spec h
    unfold g
    rw [dite_eq_left h]
    apply dist_le_zero.mp
    simpa [port,he] using hL v hv (Classical.choose h).val (Classical.choose h).property x.val x.property
  have hExt (v : Fin n) (hv : ¬ P.source v) :
      ∃ f, LipschitzWith L f ∧ EqOn (g v) f (range (port v)) := by
    have h : LipschitzOnWith L (g v) (range (port v)) := by
      apply LipschitzOnWith.of_dist_le_mul
      rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
      rw [hg v hv,hg v hv]
      exact hL v hv _ x.property _ y.property
    exact h.extend_pi
  choose e he hits using hExt
  let clip (v : Fin n) (z : Block (outputDim G d b v)) : Block (outputDim G d b v) :=
    if (G.demand v).isSome then fun k => max 0 (min 1 (z k)) else z
  let f : Analog G d b := fun v z => if h : P.source v then F v z else clip v (e v h z)
  refine ⟨f,⟨fun v hv => ?_,fun v hv => ?_⟩,?_,?_⟩
  · simpa only [f,dite_eq_left hv] using hF v hv
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    apply (dist_pi_le_iff (mul_nonneg L.coe_nonneg dist_nonneg)).mpr
    intro k
    have h : LipschitzWith L (fun z => e v hv z k) := .of_dist_le_mul fun x y =>
      (dist_le_pi_dist _ _ k).trans ((he v hv).dist_le_mul x y)
    by_cases ht : (G.demand v).isSome
    · simpa only [f,dite_eq_right hv,clip,ite_eq_left ht] using
        ((h.const_min 1).const_max 0).dist_le_mul x y
    · simpa only [f,dite_eq_right hv,clip,ite_eq_right ht] using h.dist_le_mul x y
  · intro x hx
    funext v
    apply run_unique
    intro w
    by_cases hw : P.source w
    · simpa only [f,dite_eq_left hw] using (hFY w hw x hx).symm
    have hh : e w hw (ports G w x (Y x)) = Y x w :=
      ((hits w hw) (mem_range_self (⟨x,hx⟩ : X))).symm.trans (hg w hw ⟨x,hx⟩)
    simp only [f,dite_eq_right hw,hh,clip]
    split
    · rename_i ht
      funext k
      have hk := hterm x hx ⟨w,ht⟩ k
      rw [min_eq_right hk.2,max_eq_right hk.1]
    · rfl
  · intro x v k
    have hn : ¬ P.source v := fun h => by
      have he := demandGroup_spec G v
      rw [P.wire v h] at he
      cases he
    rw [run_ports]
    simp only [f,dite_eq_right hn,clip,ite_eq_left v.property]
    exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

/-- Coordinatewise accepted error plus the missed mass, normalized by the
    actual source width and accounting for repeated terminal demands. -/
theorem format_pure_mse_accepted {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Icc (0:ℝ) 1)ᶜ = 0) (f : Analog G d b)
    (A : Set (Source d)) (hA : MeasurableSet A) {ε : ℝ} (hε : 0 ≤ ε)
    (hterm : ∀ x, ∀ v : DemandGate G, ∀ k, run G f x v k ∈ Icc (0:ℝ) 1)
    (he : ∀ x ∈ A, ∀ v : DemandGate G, ∀ k,
      dist (run G f x v k) (wanted G (demandGroup_spec G v) x k) ≤ ε) :
    normalizedMSE G μ f ≤ (n:ℝ≥0∞) * (ENNReal.ofReal (ε^2) + (iidSource μ d) Aᶜ) := by
  let ν := iidSource μ d
  let N := ∑ i, d i
  have point (x : Source d) (v : DemandGate G) (k : Fin (outputDim G d b v))
      {r : ℝ} (hr : 0 ≤ r)
      (hh : dist (run G f x v k) (wanted G (demandGroup_spec G v) x k) ≤ r) :
      ENNReal.ofReal ((run G f x v k - wanted G (demandGroup_spec G v) x k)^2) ≤
        ENNReal.ofReal (r^2) := by
    rw [Real.dist_eq] at hh
    rw [← sq_abs (run G f x v k - wanted G (demandGroup_spec G v) x k)]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (abs_nonneg _) hh _)
  have hscalar (x : Source d) {r : ℝ} (hr : 0 ≤ r)
      (hx : ∀ v : DemandGate G, ∀ k,
        dist (run G f x v k) (wanted G (demandGroup_spec G v) x k) ≤ r) :
      normalizedSquareError G f x ≤ (n:ℝ≥0∞)*ENNReal.ofReal (r^2) := by
    unfold normalizedSquareError
    have hsum : (∑ v : DemandGate G, ∑ k : Fin (outputDim G d b v),
        ENNReal.ofReal ((run G f x v k - wanted G (demandGroup_spec G v) x k)^2)) ≤
        (N:ℝ≥0∞)*((n:ℝ≥0∞)*ENNReal.ofReal (r^2)) := by
      calc
        _ ≤ ∑ _v : DemandGate G, (N:ℝ≥0∞)*ENNReal.ofReal (r^2) := by
          apply Finset.sum_le_sum
          intro v _
          have hv : outputDim G d b v ≤ N := by
            rw [outputDim,demandGroup_spec G v]
            exact Finset.single_le_sum (f := d) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
          calc
            _ ≤ ∑ _k : Fin (outputDim G d b v), ENNReal.ofReal (r^2) :=
              Finset.sum_le_sum fun k _ => point x v k hr (hx v k)
            _ ≤ _ := by simpa [nsmul_eq_mul] using
              mul_le_mul_left (show (outputDim G d b v:ℝ≥0∞) ≤ N by exact_mod_cast hv) _
        _ ≤ _ := by
          have hc : Fintype.card (DemandGate G) ≤ n := by
            simpa using Fintype.card_le_of_injective (Subtype.val : DemandGate G → Fin n) Subtype.val_injective
          simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
          rw [← mul_assoc, mul_comm (Fintype.card (DemandGate G):ℝ≥0∞),mul_assoc]
          gcongr
    change (N:ℝ≥0∞)⁻¹ * _ ≤ _
    exact (mul_le_mul_right hsum _).trans (by
      rw [← mul_assoc]
      exact mul_le_of_le_one_left' (ENNReal.inv_mul_le_one _))
  have hpt : ∀ᵐ x ∂ν, normalizedSquareError G f x ≤
      (n:ℝ≥0∞)*ENNReal.ofReal (ε^2) + (Aᶜ).indicator (fun _ => (n:ℝ≥0∞)) x := by
    filter_upwards [ae_supported_iid (d := d) measurableSet_Icc hμ] with x hx
    by_cases h : x ∈ A
    · rw [indicator_of_notMem (not_not.mpr h), add_zero]
      exact hscalar x hε (he x h)
    · rw [indicator_of_mem h]
      have hb (v : DemandGate G) (k : Fin (outputDim G d b v)) :
          dist (run G f x v k) (wanted G (demandGroup_spec G v) x k) ≤ 1 := by
        have h₁ := hterm x v k
        have h₂ : wanted G (demandGroup_spec G v) x k ∈ Icc (0:ℝ) 1 := hx _ _
        rw [Real.dist_eq,abs_le]
        exact ⟨by linarith [h₁.1,h₂.2],by linarith [h₁.2,h₂.1]⟩
      simpa using (hscalar x zero_le_one hb).trans (le_add_of_nonneg_left zero_le)
  apply (lintegral_mono_ae hpt).trans
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ,mul_one,
    lintegral_indicator hA.compl, setLIntegral_const,mul_add]

#print axioms Network.format_pure_realize_on
#print axioms Network.format_pure_mse_accepted

end Network
