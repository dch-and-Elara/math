import Network.FormatPureRMS
import Network.FormatOuterResolution
import Network.WindowLower

namespace Network

open Set Filter MeasureTheory
open scoped _root_.Topology NNReal ENNReal

variable {s n : ℕ} {G : Topology s n} {d : Fin s → ℕ} {b : Fin n → ℕ}

/-- Round the reached wires. An unrounded terminal followed by `Q` gives
    exactly the output of the finite-label diagram. -/
theorem format_pure_mesh_diagram (P : FormatPureSources G) (f : Analog G d b)
    {R : ℝ} {L : Fin n → NNReal} (hR : 0 ≤ R) (hf : FormatPureAdmissible P R L f)
    {M η : ℝ} (hM : 1 ≤ M) (hLM : ∀ v, 2*(L v:ℝ) ≤ M) (hη : 0 < η)
    {a : ℕ} (Q : ℝ → Fin a) :
    let B := ⌈M^n*(2*R+η)/η⌉₊
    ∃ (F : LabelDiagram G d b a (2*B+1)) (out : Source d → Values d b G),
      (∀ v, Measurable (fun x => out x v)) ∧
      (∀ x v, dist (out x v) (run G f x v) ≤ M^n*η) ∧
      (∀ x (v : DemandGate G) k, (run G F x v k).val = (Q (out x v k)).val) := by
  let B := ⌈M^n*(2*R+η)/η⌉₊
  let c : Values d b G := run G f 0
  let q (v : Fin n) (z : Block (outputDim G d b v)) := fun k => gridRound (c v k) η (z k)
  let fq := quantizedInputs G f q
  have hq (v : Fin n) (z : Block (outputDim G d b v)) : dist (q v z) z ≤ η :=
    (dist_pi_le_iff hη.le).mpr fun k => gridRound_error (c v k) (z k) hη
  have hqm (v : Fin n) : Measurable (q v) := by
    apply Measurable.of_eval
    intro k
    have h : Measurable (gridRound (c v k) η) :=
      measurable_const.add (measurable_const.mul ((measurable_of_countable (Int.cast : ℤ → ℝ)).comp
        (Int.measurable_floor.comp ((measurable_id.sub_const _).div_const _))))
    exact h.comp (measurable_pi_apply k)
  let labels := labelOutput G B c η Q
  let F : LabelDiagram G d b a (2*B+1) := fun v p => labels v (f v (p.1,fun w =>
    readWire G c η (G.incomingWire v w w.property) (p.2 w)))
  have hpow (w : Fin n) : M^(w.val+1) ≤ M^n := pow_le_pow_right₀ hM (Nat.succ_le_of_lt w.isLt)
  have hrad (x : Source d) (v : Fin n) (hv : P.source v) : dist (run G f x v) (c v) ≤ 2*R := by
    rw [show c v = run G f 0 v from rfl, run_ports G f x, run_ports G f 0]
    have hx := (hf.1 v hv).2 (ports G v x (run G f x))
    have hz := (hf.1 v hv).2 (ports G v 0 (run G f 0))
    exact (dist_le_norm_add_norm _ _).trans (by linarith)
  have hbound (x : Source d) (w : Fin n) : dist (run G fq x w) (c w) ≤ η*B := calc
    _ ≤ M^(w.val+1)*(2*R+η) := format_pure_propagation P f q hf.2 hM hLM
      (by positivity) hη.le (hrad x) hq w
    _ ≤ M^n*(2*R+η) := mul_le_mul_of_nonneg_right (hpow w) (by positivity)
    _ ≤ _ := by rw [mul_comm η]; exact (div_le_iff₀ hη).mp (Nat.le_ceil _)
  have hrun (x : Source d) (w : Fin n) : run G F x w = labels w (run G fq x w) := by
    apply run_unique
    intro u
    rw [run_ports G fq x u]
    change labels u (f u (fun j => x j, fun j : G.incoming u => q j (run G fq x j))) =
      labels u (f u (fun j => x j, fun j : G.incoming u =>
        readWire G c η (G.incomingWire u j j.property) (labels j (run G fq x j))))
    congr 2
    apply Prod.ext
    · rfl
    · funext j
      exact (readWire_labelOutput G B c hη Q (G.incomingWire u j j.property)
        (run G fq x j) (hbound x j)).symm
  refine ⟨F,run G fq,?_,?_,?_⟩
  · intro v
    apply format_run_measurable
    intro w
    exact (format_pure_all_measurable P f hf w).comp (measurable_fst.prodMk
      (Measurable.of_eval fun j => (hqm j.val).comp ((measurable_pi_apply j).comp measurable_snd)))
  · intro x v
    have he := format_pure_propagation P f q hf.2 hM hLM (E := 0) le_rfl hη.le
      (x := x) (y := x) (fun _ _ => by simp) hq v
    rw [zero_add] at he
    exact he.trans (mul_le_mul_of_nonneg_right (hpow v) hη.le)
  · intro x v k
    have hv : G.demand v ≠ none := by rw [demandGroup_spec G v]; simp
    simp only [hrun, labels, labelOutput, dite_eq_right hv, Fin.val_cast]

/-- Normalized Hamming cost at the terminal gates for a fixed scalar label. -/
noncomputable def formatPureLabelLoss {a W : ℕ} (Q : ℝ → Fin a)
    (F : LabelDiagram G d b a W) (x : Source d) : ℝ≥0∞ :=
  (↑(∑ i, d i) : ℝ≥0∞)⁻¹ * ∑ v : DemandGate G, ∑ k : Fin (outputDim G d b v),
    if (run G F x v k).val = (Q (wanted G (demandGroup_spec G v) x k)).val then 0 else 1

theorem format_pure_label_loss_projection {a W : ℕ} (Q : ℝ → Fin a)
    (F : LabelDiagram G d b a W) (x : Source d) (v : DemandGate G) :
    (↑(∑ i, d i) : ℝ≥0∞)⁻¹ * ENNReal.ofReal
      (misses (demandLabels G (demandGroup_spec G v) (run G F x v))
        (wordLabel Q (x (demandGroup G v)))) ≤ formatPureLabelLoss Q F x := by
  unfold formatPureLabelLoss
  apply mul_le_mul_right
  apply le_trans _ (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ v))
  unfold misses
  let e := finCongr (show outputDim G d b v = d (demandGroup G v) from by
    simp [outputDim,demandGroup_spec G v])
  rw [← e.sum_comp, ENNReal.ofReal_sum_of_nonneg (fun i _ => by split <;> norm_num)]
  apply Finset.sum_le_sum
  intro k _
  simp only [wordLabel,demandLabels,Equiv.coe_fn_mk,e,finCongr_apply,Fin.cast_cast,
    Fin.cast_eq_self,wanted,Fin.ext_iff,Fin.val_cast]
  rw [apply_ite ENNReal.ofReal, ENNReal.ofReal_zero, ENNReal.ofReal_one]
  exact le_rfl

private noncomputable def formatPureRead {a d t : ℕ} (w : Digits 2 t → Digits a d) (r : ℝ)
    (z : Digits a d) : Digits 2 t :=
  if h : ∃ u, misses (w u) z ≤ r*d then h.choose else 0

private theorem formatPureRead_correct {a d t : ℕ} (w : Digits 2 t → Digits a d) {r : ℝ}
    (hw : ∀ u v, u ≠ v → (2*r)*d < misses (w u) (w v)) {u : Digits 2 t} {z : Digits a d}
    (hu : misses (w u) z ≤ r*d) : formatPureRead w r z = u := by
  classical
  have he : ∃ u, misses (w u) z ≤ r*d := ⟨u, hu⟩
  rw [formatPureRead, dite_eq_left he]
  by_contra hn
  have hh := misses_triangle (w he.choose) z (w u)
  rw [misses_comm z (w u)] at hh
  linarith only [he.choose_spec, hw _ _ hn, hh, hu]

/-- Pack a low-cost Cartesian family of raw codebooks and keep the
    independently chosen raw representatives local to their sources. -/
theorem format_pure_take_books {a W : ℕ} [NeZero W] {A : Fin s → ℕ} {c : Fin n → ℕ}
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : μ (Icc (0:ℝ) 1)ᶜ = 0)
    (Q : ℝ → Fin a) (hQ : Measurable Q) (F : LabelDiagram G d b a W)
    (hm : Measurable (formatPureLabelLoss Q F))
    {r τ : ℝ} (hr : 0 < r) (hτ : 0 < τ)
    (hsize : ∀ i, A i ≠ 0 → 0 < d i ∧ 16*a ≤ d i ∧ τ*(∑ j, d j : ℕ) ≤ d i)
    (hbits : ∀ i, A i ≠ 0 → (A i:ℝ)*Real.log 2 ≤ d i *
      (shannon (atomMass μ Q)-6-(2*r)*Real.log ((a:ℝ)+1)))
    (hw : ∀ v, G.demand v = none → W^b v ≤ 2^c v) :
    ∃ g : Discrete G A c 2 2, ENNReal.ofReal (binaryBlockError G g) ≤
      (ENNReal.ofReal (τ*r))⁻¹ * (2^s * ∫⁻ x, formatPureLabelLoss Q F x ∂iidSource μ d) := by
  classical
  let C (i : Fin s) (e : Digits 2 (A i) → Block (d i)) :=
    ∀ u v, u ≠ v → (2*r)*(d i) < misses (wordLabel Q (e u)) (wordLabel Q (e v))
  have sel (i : Fin s) (g : Block (d i) → ℝ≥0∞) (hg : Measurable g) :
      ∃ e : Digits 2 (A i) → Block (d i), C i e ∧
        ∀ u, g (e u) ≤ 2*∫⁻ x, g x ∂Measure.pi (fun _ : Fin (d i) => μ) := by
    by_cases hi : A i = 0
    · have hlow := large_low_cost (Measure.pi (fun _ : Fin (d i) => μ)) g hg
      obtain ⟨x,hx⟩ := nonempty_of_measure_ne_zero (μ := Measure.pi (fun _ : Fin (d i) => μ))
        (fun h => by rw [measureReal_def,h,ENNReal.toReal_zero] at hlow; norm_num at hlow)
      have : IsEmpty (Fin (A i)) := by rw [hi]; infer_instance
      exact ⟨fun _ => x,fun u v h => (h (Subsingleton.elim _ _)).elim,fun _ => hx⟩
    · obtain ⟨e,_,he,hc⟩ := format_choose_outer_book measurableSet_Icc hμ Q hQ (hsize i hi).1
        (hsize i hi).2.1 (show 0 ≤ 2*r by positivity) (hbits i hi) g hg
      exact ⟨e,he,hc⟩
  obtain ⟨E,hE,hsum⟩ := product_selection (fun i => Measure.pi (fun _ : Fin (d i) => μ)) C
    sel _ hm
  let read (i : Fin s) := formatPureRead (fun u => wordLabel Q (E i u)) r
  obtain ⟨g,hg⟩ := recode_label_diagram G F E read hw
  refine ⟨g,?_⟩
  refine (blockError_from_sum G g (fun x => formatPureLabelLoss Q F (fun i => E i (x i)))
    (mul_pos hτ hr) (C := 1) (Z := 2^s * ∫⁻ x, formatPureLabelLoss Q F x ∂iidSource μ d) ?_ ?_).trans
      (by rw [one_mul])
  · intro x hx
    obtain ⟨v,hv⟩ := not_forall.mp hx
    let i := demandGroup G v
    let raw : Source d := fun j => E j (x j)
    let z := demandLabels G (demandGroup_spec G v) (run G F raw v)
    have hfail : read i z ≠ x i := by
      intro h
      apply hv
      apply (demandLabels G (demandGroup_spec G v)).injective
      rw [demandLabels_wanted,hg]
      exact h
    have hi : A i ≠ 0 := by
      intro h
      have : IsEmpty (Fin (A i)) := by rw [h]; infer_instance
      exact hfail (Subsingleton.elim _ _)
    have hm' : r*(d i) ≤ misses z (wordLabel Q (raw i)) := by
      apply le_of_not_gt
      intro h
      apply hfail
      apply formatPureRead_correct _ (hE i)
      rw [misses_comm]
      exact h.le
    have hN : 0 < ∑ j, d j := (hsize i hi).1.trans_le
      (Finset.single_le_sum (f := d) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
    have hbound := ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left (hsize i hi).2.2 hr.le).trans hm')
    rw [show r*(τ*(↑(∑ j, d j) : ℝ)) = (τ*r)*↑(∑ j, d j) by ring,
      ENNReal.ofReal_mul (by positivity : 0 ≤ τ*r),ENNReal.ofReal_natCast] at hbound
    rw [one_mul]
    apply (format_pure_label_loss_projection Q F raw v).trans' ?_
    rwa [← ENNReal.mul_le_iff_le_inv (by exact_mod_cast hN.ne') (by finiteness), mul_comm _ (ENNReal.ofReal _)]
  · rw [← mul_assoc]
    exact hsum

#print axioms Network.format_pure_mesh_diagram
#print axioms Network.format_pure_take_books

/-- The true i.i.d. law pays for either the boundary coordinates or the
    squared reconstruction error. No raw coordinates are given to the sinks. -/
theorem format_pure_quantized_outer {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Icc (0:ℝ) 1)ᶜ = 0) (P : FormatPureSources G) (f : Analog G d b)
    {R : ℝ} {L : Fin n → NNReal} (hR : 0 ≤ R) (hf : FormatPureAdmissible P R L f)
    {M η a c t τ r : ℝ} (hM : 1 ≤ M) (hLM : ∀ v, 2*(L v:ℝ) ≤ M)
    (hη : 0 < η) (ha : 0 < a) (ht : 0 < t) (hgain : M^n*η ≤ t/2) (hr : 0 < r) (hτ : 0 < τ)
    {N : ℕ} {A : Fin s → ℕ} {w : Fin n → ℕ}
    (hsize : ∀ i, A i ≠ 0 → 0 < d i ∧ 16*(2*N+1) ≤ d i ∧ τ*(∑ j, d j : ℕ) ≤ d i)
    (hbits : ∀ i, A i ≠ 0 → (A i:ℝ)*Real.log 2 ≤ d i *
      (shannon (atomMass μ (formatFiniteShift N c a))-6-(2*r)*Real.log (((2*N+1 : ℕ):ℝ)+1)))
    (hw : ∀ v, G.demand v = none → (2*⌈M^n*(2*R+η)/η⌉₊+1)^b v ≤ 2^w v) :
    ∃ g : Discrete G A w 2 2, ENNReal.ofReal (binaryBlockError G g) ≤
      (ENNReal.ofReal (τ*r))⁻¹ * (2^s * ((n:ℝ≥0∞)*μ {x | ¬ FormatCellMargin c a t x} +
        (ENNReal.ofReal ((t/2)^2))⁻¹ * normalizedMSE G μ f)) := by
  classical
  let Q := formatFiniteShift N c a
  obtain ⟨F,out,hom,hout,hF⟩ := format_pure_mesh_diagram P f hR hf hM hLM hη Q
  let ν := iidSource μ d
  let D := ∑ i, d i
  let S : Set ℝ := {x | ¬ FormatCellMargin c a t x}
  let κ := (ENNReal.ofReal ((t/2)^2))⁻¹
  have hκ : κ ≠ ∞ := ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hQ := formatFiniteShift_measurable N c a
  let miss (v : DemandGate G) (k : Fin (outputDim G d b v)) (x : Source d) : ℝ≥0∞ :=
    if (Q (out x v k)).val = (Q (wanted G (demandGroup_spec G v) x k)).val then 0 else 1
  have hmiss : ∀ x, formatPureLabelLoss Q F x = (D:ℝ≥0∞)⁻¹ * ∑ v : DemandGate G, ∑ k, miss v k x := by
    intro x
    simp only [formatPureLabelLoss,hF,miss,D]
  have hmeas (v : DemandGate G) (k : Fin (outputDim G d b v)) : Measurable (miss v k) :=
    (measurable_of_finite (fun z : Fin (2*N+1) × Fin (2*N+1) =>
      if z.1.val = z.2.val then (0:ℝ≥0∞) else 1)).comp
      ((hQ.comp ((measurable_pi_apply k).comp (hom v))).prodMk
        (hQ.comp ((measurable_pi_apply k).comp
          (wantedLinear G (d := d) (b := b) (demandGroup_spec G v)).continuous.measurable)))
  have hm : Measurable (formatPureLabelLoss Q F) := by
    rw [funext hmiss]
    exact Measurable.const_mul (Finset.measurable_sum _ fun v _ => Finset.measurable_sum _ fun k _ =>
      hmeas v k) _
  let : NeZero (2*⌈M^n*(2*R+η)/η⌉₊+1) := ⟨by omega⟩
  obtain ⟨g,hg⟩ := format_pure_take_books hμ Q hQ F hm hr hτ hsize hbits hw
  refine ⟨g,hg.trans (mul_le_mul_right (mul_le_mul_right ?_ _) _)⟩
  have hS : MeasurableSet S := by
    have hI : Measurable (fun x => (formatShiftedIndex c a x : ℝ)) :=
      (measurable_of_countable (Int.cast : ℤ → ℝ)).comp
        (Int.measurable_floor.comp ((measurable_id.sub_const c).div_const a))
    exact ((measurableSet_le ((hI.const_mul a).const_add c |>.add_const t) measurable_id).inter
      (measurableSet_le measurable_id (((hI.add_const 1).const_mul a).const_add c |>.sub_const t))).compl
  let target (v : DemandGate G) (k : Fin (outputDim G d b v)) (x : Source d) :=
    wanted G (demandGroup_spec G v) x k
  let loss (v : DemandGate G) (k : Fin (outputDim G d b v)) (x : Source d) :=
    ENNReal.ofReal ((run G f x v k - target v k x)^2)
  let boundary (v : DemandGate G) (k : Fin (outputDim G d b v)) (x : Source d) :=
    S.indicator (fun _ => (1:ℝ≥0∞)) (target v k x)
  have htar (v : DemandGate G) (k : Fin (outputDim G d b v)) :
      MeasurePreserving (target v k) ν μ :=
    (measurePreserving_eval (fun _ : Fin (d (demandGroup G v)) => μ)
      (Fin.cast (by simp [outputDim,demandGroup_spec G v]) k)).comp
      (measurePreserving_eval (fun i => Measure.pi (fun _ : Fin (d i) => μ)) (demandGroup G v))
  have hml (v : DemandGate G) (k : Fin (outputDim G d b v)) : Measurable (loss v k) :=
    ((((measurable_pi_apply k).comp (format_run_measurable f (format_pure_all_measurable P f hf) v)).sub
      (htar v k).measurable).pow_const 2).ennreal_ofReal
  have hmb (v : DemandGate G) (k : Fin (outputDim G d b v)) : Measurable (boundary v k) :=
    (measurable_const.indicator hS).comp (htar v k).measurable
  have hbint (v : DemandGate G) (k : Fin (outputDim G d b v)) : ∫⁻ x, boundary v k x ∂ν = μ S := by
    calc
      _ = ∫⁻ z, S.indicator (fun _ => (1:ℝ≥0∞)) z ∂μ :=
        (htar v k).lintegral_comp (measurable_const.indicator hS)
      _ = _ := lintegral_indicator_one hS
  have hcharge (x : Source d) (v : DemandGate G) (k : Fin (outputDim G d b v)) :
      miss v k x ≤ boundary v k x + κ*loss v k x := by
    by_cases hh : (Q (out x v k)).val = (Q (target v k x)).val
    · simp [miss,target,hh]
    by_cases hb : target v k x ∈ S
    · rw [show miss v k x = 1 from ite_eq_right hh,show boundary v k x = 1 from indicator_of_mem hb _]
      exact le_add_of_nonneg_right zero_le
    · rw [show miss v k x = 1 from ite_eq_right hh,show boundary v k x = 0 from indicator_of_notMem hb _,zero_add]
      have he : t/2 ≤ dist (run G f x v k) (target v k x) := by
        by_contra! hn
        apply hh
        have hu := ((dist_le_pi_dist (out x v) (run G f x v) k).trans (hout x v)).trans hgain
        have hd := (dist_triangle _ (run G f x v k) (target v k x)).trans_lt (add_lt_add_of_le_of_lt hu hn)
        apply congrArg Fin.val
        apply formatFiniteShift_of_eq
        exact format_round_stable ha (not_not.mp hb) (by rw [← Real.dist_eq]; linarith)
      have hmul : ENNReal.ofReal ((t/2)^2) ≤ loss v k x := by
        rw [Real.dist_eq] at he
        unfold loss
        exact ENNReal.ofReal_le_ofReal (by simpa only [sq_abs] using pow_le_pow_left₀ (by positivity) he 2)
      have hz : ENNReal.ofReal ((t/2)^2) ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
      exact (ENNReal.inv_mul_cancel hz ENNReal.ofReal_ne_top).symm.le.trans (mul_le_mul_right hmul _)
  have hbnd : (∫⁻ x, (D:ℝ≥0∞)⁻¹ * ∑ v : DemandGate G, ∑ k, boundary v k x ∂ν) ≤
      (n:ℝ≥0∞)*μ S := by
    rw [lintegral_const_mul _ (Finset.measurable_sum _ fun v _ => Finset.measurable_sum _ fun k _ => hmb v k),
      lintegral_finsetSum _ (fun v _ => Finset.measurable_sum _ fun k _ => hmb v k)]
    simp_rw [lintegral_finsetSum _ (fun k _ => hmb _ k),hbint]
    have hc : Fintype.card (DemandGate G) ≤ n := by
      simpa using Fintype.card_le_of_injective (Subtype.val : DemandGate G → Fin n) Subtype.val_injective
    apply le_trans (mul_le_mul_right (show (∑ v : DemandGate G, ∑ _ : Fin (outputDim G d b v), μ S) ≤
        (D:ℝ≥0∞)*((n:ℝ≥0∞)*μ S) from ?_) _)
    · rw [← mul_assoc]
      exact mul_le_of_le_one_left' (ENNReal.inv_mul_le_one _)
    · calc
        _ ≤ ∑ _v : DemandGate G, (D:ℝ≥0∞)*μ S := by
          apply Finset.sum_le_sum
          intro v _
          have hv : outputDim G d b v ≤ D := by
            rw [outputDim,demandGroup_spec G v]
            exact Finset.single_le_sum (f := d) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
          simpa [nsmul_eq_mul] using mul_le_mul_left
            (show (outputDim G d b v:ℝ≥0∞) ≤ D by exact_mod_cast hv) (μ S)
        _ ≤ _ := by
          simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
          rw [← mul_assoc, mul_comm (Fintype.card (DemandGate G):ℝ≥0∞),mul_assoc]
          gcongr
  calc
    _ ≤ ∫⁻ x, ((D:ℝ≥0∞)⁻¹ * ∑ v : DemandGate G, ∑ k, boundary v k x) +
        κ*normalizedSquareError G f x ∂ν := by
      apply lintegral_mono
      intro x
      rw [hmiss]
      change _ ≤ (D:ℝ≥0∞)⁻¹ * (∑ v : DemandGate G, ∑ k, boundary v k x) +
        κ * ((D:ℝ≥0∞)⁻¹ * ∑ v : DemandGate G, ∑ k, loss v k x)
      rw [mul_left_comm κ,← mul_add]
      apply mul_le_mul_right
      rw [Finset.mul_sum,← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro v _
      rw [Finset.mul_sum,← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun k _ => hcharge x v k
    _ ≤ _ := by
      rw [lintegral_add_left (Measurable.const_mul (Finset.measurable_sum _ fun v _ =>
        Finset.measurable_sum _ fun k _ => hmb v k) _), lintegral_const_mul' _ _ hκ]
      exact add_le_add_left hbnd _

#print axioms Network.format_pure_quantized_outer

end Network
