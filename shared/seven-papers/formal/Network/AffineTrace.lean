import Network.Robust
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Pi

namespace Network

open scoped _root_.Topology
open ContinuousLinearMap

variable {s n : ℕ} (G : Topology s n) {d : Fin s → ℕ} {b : Fin n → ℕ}

/-- Source encoder wires are assigned to their own group. Their realizations
    are independent deterministic functions of that group's raw block. -/
structure SourceLayout (G : Topology s n) where
  origin : Fin n → Option (Fin s)
  raw_access : ∀ v i, origin v = some i → i ∈ G.raw v
  output_wire : ∀ v i, origin v = some i → G.demand v = none

abbrev Slots (R : SourceLayout G) (i : Fin s) :=
  {v : Fin n // R.origin v = some i}

abbrev SourceWires (R : SourceLayout G) (d : Fin s → ℕ) (b : Fin n → ℕ) :=
  (i : Fin s) → (v : Slots G R i) → Block (outputDim G d b v)

abbrev WireBlock (R : SourceLayout G) (d : Fin s → ℕ) (b : Fin n → ℕ) (i : Fin s) :=
  (v : Slots G R i) → Block (outputDim G d b v)

abbrev TraceInputs (R : SourceLayout G) (d : Fin s → ℕ) (b : Fin n → ℕ) :=
  Source d × SourceWires G R d b

abbrev TraceResidual (d : Fin s → ℕ) (b : Fin n → ℕ) :=
  (v : DemandGate G) → Block (outputDim G d b v)

noncomputable def freezeSource (R : SourceLayout G) (f : Linear G d b)
    (bias : Values d b G) (z : SourceWires G R d b) : Analog G d b :=
  fun v p => if h : R.origin v = none then f v p + bias v else
    let h' := Option.ne_none_iff_exists'.mp h
    z (Classical.choose h') ⟨v, Classical.choose_spec h'⟩

theorem freezeSource_update (R : SourceLayout G) (f : Linear G d b) (bias : Values d b G)
    (z : SourceWires G R d b) (v : Fin n) {i : Fin s} (h : R.origin v = some i)
    (p : Inputs G (fun a => Block (d a)) (fun w => Block (outputDim G d b w)) v) :
    freezeSource G R f bias z v p = z i ⟨v,h⟩ := by
  unfold freezeSource
  rw [dite_eq_right (by simp [h] : R.origin v ≠ none)]
  have hs (j : Fin s) (hj : R.origin v = some j) : z j ⟨v,hj⟩ = z i ⟨v,h⟩ := by
    have hji := Option.some.inj (hj.symm.trans h)
    subst j
    rfl
  exact hs _ _

noncomputable def traceLinearRun (R : SourceLayout G) (f : Linear G d b) (v : Fin n) :
    TraceInputs G R d b →L[ℝ] Block (outputDim G d b v) :=
  if h : R.origin v = none then
    f v |>.comp (((ContinuousLinearMap.pi fun i : G.raw v =>
      ContinuousLinearMap.proj i.val).comp (ContinuousLinearMap.fst ℝ _ _)).prod
      (ContinuousLinearMap.pi fun w : G.incoming v => traceLinearRun R f w.val))
  else
    let h' := Option.ne_none_iff_exists'.mp h
    let i := Classical.choose h'
    ((ContinuousLinearMap.proj (⟨v, Classical.choose_spec h'⟩ : Slots G R i) :
      WireBlock G R d b i →L[ℝ] Block (outputDim G d b v)).comp
      (ContinuousLinearMap.proj i : SourceWires G R d b →L[ℝ] WireBlock G R d b i)).comp
      (ContinuousLinearMap.snd ℝ _ _)
termination_by v.val
decreasing_by exact G.earlier v w w.property

theorem traceLinearRun_update (R : SourceLayout G) (f : Linear G d b)
    (v : Fin n) {i : Fin s} (h : R.origin v = some i) (p : TraceInputs G R d b) :
    traceLinearRun G R f v p = p.2 i ⟨v,h⟩ := by
  rw [traceLinearRun, dite_eq_right (by simp [h] : R.origin v ≠ none)]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply]
  have hs (j : Fin s) (hj : R.origin v = some j) : p.2 j ⟨v,hj⟩ = p.2 i ⟨v,h⟩ := by
    have hji := Option.some.inj (hj.symm.trans h)
    subst j
    rfl
  exact hs _ _

set_option maxHeartbeats 1700000 in
/-- All downstream affine compositions, retaining the actual designated ports.
    The intercept is the run with both raw inputs and source encoder wires zero. -/
theorem trace_run_decompose (R : SourceLayout G) (f : Linear G d b) (bias : Values d b G)
    (x : Source d) (z : SourceWires G R d b) (v : Fin n) :
    run G (freezeSource G R f bias z) x v =
      traceLinearRun G R f v (x,z) + run G (freezeSource G R f bias 0) 0 v := by
  let zeroRun := run G (freezeSource G R f bias 0) 0
  apply run_unique G _ x (fun w => traceLinearRun G R f w (x,z) + zeroRun w) _ v
  intro w
  by_cases hw : R.origin w = none
  · have hz : zeroRun w = f w (ports G w 0 zeroRun) + bias w := by
      dsimp only [zeroRun]
      rw [run_ports G _ 0 w]
      exact dite_eq_left hw
    have hl : traceLinearRun G R f w (x,z) =
        f w (ports G w x (fun v => traceLinearRun G R f v (x,z))) := by
      rw [traceLinearRun, dite_eq_left hw]
      rfl
    rw [show freezeSource G R f bias z w _ = f w _ + bias w from dite_eq_left hw, hz, hl]
    have hp : ports G w x (fun v => traceLinearRun G R f v (x,z) + zeroRun v) =
        ports G w x (fun v => traceLinearRun G R f v (x,z)) + ports G w 0 zeroRun := by
      apply Prod.ext
      · funext i
        change x i = x i + 0
        simp
      · rfl
    rw [hp, map_add, add_assoc]
  · obtain ⟨i,hi⟩ := Option.ne_none_iff_exists'.mp hw
    have hz : zeroRun w = 0 := by
      dsimp only [zeroRun]
      rw [run_ports G _ 0 w, freezeSource_update G R f bias 0 w hi]
      rfl
    rw [hz, traceLinearRun_update G R f w hi, add_zero, freezeSource_update G R f bias z w hi]

noncomputable def linearTraceResidual (R : SourceLayout G) (f : Linear G d b) :
    TraceInputs G R d b →L[ℝ] TraceResidual G d b :=
  ContinuousLinearMap.pi fun v =>
    traceLinearRun G R f v - (wantedLinear G (demandGroup_spec G v)).comp
      (ContinuousLinearMap.fst ℝ _ _)

noncomputable def traceBias (R : SourceLayout G) (f : Linear G d b) (bias : Values d b G) :
    TraceResidual G d b := fun v => run G (freezeSource G R f bias 0) 0 v

def TraceExactAt (R : SourceLayout G) (f : Linear G d b) (bias : Values d b G)
    (enc : ∀ i, Block (d i) → WireBlock G R d b i) (x : Source d) : Prop :=
  ∀ v : DemandGate G, run G (freezeSource G R f bias (fun i => enc i (x i))) x v =
    wanted G (demandGroup_spec G v) x

theorem trace_exact_iff_residual (R : SourceLayout G) (f : Linear G d b) (bias : Values d b G)
    (enc : ∀ i, Block (d i) → WireBlock G R d b i) (x : Source d) :
    TraceExactAt G R f bias enc x ↔
      linearTraceResidual G R f (x, fun i => enc i (x i)) + traceBias G R f bias = 0 := by
  constructor
  · intro h
    funext v
    have he := h v
    rw [trace_run_decompose] at he
    change traceLinearRun G R f v (x,fun i => enc i (x i)) -
      wanted G (demandGroup_spec G v) x + traceBias G R f bias v = 0
    exact (sub_add_eq_add_sub ..).trans (sub_eq_zero.mpr he)
  · intro h v
    have he := congrFun h v
    change traceLinearRun G R f v (x,fun i => enc i (x i)) -
      wanted G (demandGroup_spec G v) x + traceBias G R f bias v = 0 at he
    rw [trace_run_decompose]
    exact sub_eq_zero.mp ((sub_add_eq_add_sub ..).symm.trans he)

#print axioms Network.trace_run_decompose
#print axioms Network.trace_exact_iff_residual

noncomputable def traceRawColumn (R : SourceLayout G) (f : Linear G d b) (i : Fin s) :
    Block (d i) →ₗ[ℝ] TraceResidual G d b :=
  (linearTraceResidual G R f).toLinearMap.comp
    ((LinearMap.inl ℝ _ _).comp (LinearMap.single ℝ (fun i => Block (d i)) i))

noncomputable def traceWireColumn (R : SourceLayout G) (f : Linear G d b) (i : Fin s) :
    WireBlock G R d b i →ₗ[ℝ] TraceResidual G d b :=
  (linearTraceResidual G R f).toLinearMap.comp
    ((LinearMap.inr ℝ _ _).comp (LinearMap.single ℝ (fun i => WireBlock G R d b i) i))

theorem trace_residual_sum (R : SourceLayout G) (f : Linear G d b)
    (x : Source d) (z : SourceWires G R d b) :
    linearTraceResidual G R f (x,z) =
      ∑ i, (traceWireColumn G R f i (z i) + traceRawColumn G R f i (x i)) := by
  have he : (∑ i, ((LinearMap.inr ℝ (Source d) _)
        (LinearMap.single ℝ (fun i => WireBlock G R d b i) i (z i)) +
      (LinearMap.inl ℝ _ (SourceWires G R d b))
        (LinearMap.single ℝ (fun i => Block (d i)) i (x i)))) = (x,z) := by
    apply Prod.ext
    · simp [Prod.fst_sum, LinearMap.single_apply, LinearMap.sum_single_apply]
    · simp [Prod.snd_sum, LinearMap.single_apply, LinearMap.sum_single_apply]
  have h := congrArg (linearTraceResidual G R f) he
  rw [map_sum] at h
  rw [← h]
  exact Finset.sum_congr rfl fun i _ => map_add _ _ _

noncomputable def sourceLinearDiagram (R : SourceLayout G) (f : Linear G d b)
    (enc : ∀ i, Block (d i) →L[ℝ] WireBlock G R d b i) : Linear G d b :=
  fun v => if h : R.origin v = none then f v else
    let h' := Option.ne_none_iff_exists'.mp h
    let i := Classical.choose h'
    let hi := Classical.choose_spec h'
    ((ContinuousLinearMap.proj (⟨v,hi⟩ : Slots G R i) :
      WireBlock G R d b i →L[ℝ] Block (outputDim G d b v)).comp (enc i)).comp
      ((ContinuousLinearMap.proj (⟨i,R.raw_access v i hi⟩ : G.raw v)).comp
        (ContinuousLinearMap.fst ℝ _ _))

theorem sourceLinearDiagram_run (R : SourceLayout G) (f : Linear G d b)
    (enc : ∀ i, Block (d i) →L[ℝ] WireBlock G R d b i) (x : Source d) (v : Fin n) :
    run G (fun v => sourceLinearDiagram G R f enc v) x v =
      run G (freezeSource G R f 0 (fun i => enc i (x i))) x v := by
  apply run_unique
  intro w
  rw [run_ports]
  by_cases hw : R.origin w = none
  · simp [sourceLinearDiagram, freezeSource, hw]
  · simp [sourceLinearDiagram, freezeSource, hw, ports]

theorem trace_bias_zero (R : SourceLayout G) (f : Linear G d b) :
    traceBias G R f 0 = 0 := by
  funext v
  change run G (freezeSource G R f 0 0) 0 v = (fun w : Fin n => (0 : Values d b G) w) v
  apply run_unique
  intro w
  by_cases hw : R.origin w = none
  · simp [ports, freezeSource, hw]
    change 0 = f w 0
    rw [map_zero]
  · simp [freezeSource, hw]

/-- If each independent raw group's residual image can be canceled by its own
    encoder wires, the same physical DAG has an exact real-linear realization. -/
theorem affine_trace_linear_of_image_containments (R : SourceLayout G) (f : Linear G d b)
    (h : ∀ i, LinearMap.range (traceRawColumn G R f i) ≤
      LinearMap.range (traceWireColumn G R f i)) :
    ∃ g : Linear G d b, Exact G Set.univ (fun v => g v) := by
  have he (i : Fin s) : ∃ E : Block (d i) →L[ℝ] WireBlock G R d b i,
      ∀ x, traceWireColumn G R f i (E x) = -traceRawColumn G R f i x := by
    let A := traceWireColumn G R f i
    let B := traceRawColumn G R f i
    let D : Block (d i) →ₗ[ℝ] A.range :=
      (-B).codRestrict A.range (fun x => by
        change -B x ∈ A.range
        exact A.range.neg_mem (h i ⟨x,rfl⟩))
    obtain ⟨Q,hQ⟩ := A.rangeRestrict.exists_rightInverse_of_surjective A.range_rangeRestrict
    refine ⟨(Q.comp D).toContinuousLinearMap, fun x => ?_⟩
    exact congrArg Subtype.val (DFunLike.congr_fun hQ (D x))
  choose enc henc using he
  let g := sourceLinearDiagram G R f enc
  refine ⟨g, fun x _ v i hv => ?_⟩
  change run G (fun v => sourceLinearDiagram G R f enc v) x v = wanted G hv x
  rw [sourceLinearDiagram_run]
  have hzero : linearTraceResidual G R f (x,fun i => enc i (x i)) + traceBias G R f 0 = 0 := by
    rw [trace_residual_sum, trace_bias_zero]
    simp only [henc, neg_add_cancel, Finset.sum_const_zero, add_zero]
  let w : DemandGate G := ⟨v, by simp [hv]⟩
  have hw := (trace_exact_iff_residual G R f 0 (fun i => enc i) x).mpr hzero w
  have hWanted (a a' : Fin s) (ha : G.demand v = some a) (ha' : G.demand v = some a') :
      wanted G (b := b) ha x = wanted G ha' x := by
    have he := Option.some.inj (ha.symm.trans ha')
    subst a'
    rfl
  exact hw.trans (hWanted _ _ (demandGroup_spec G w) hv)

#print axioms Network.affine_trace_linear_of_image_containments

end Network
