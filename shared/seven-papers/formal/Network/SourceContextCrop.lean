import Network.SourceCrop
import Network.SourceContextSelection

namespace Network.Source
open Set Filter MeasureTheory
open scoped ENNReal

variable {s n : ℕ} (G : Topology s n) {d : Fin s → ℕ} {b : Fin n → ℕ}
  {Z : Type*} [MeasurableSpace Z] {ρ : Measure Z} [IsProbabilityMeasure ρ]
  {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

/-- A scalar conditional coupling with a common scale and arbitrary context offsets.
    At a discarded coordinate the sample is frozen by the context. -/
structure ContextZoom (ρ : Measure Z) (ν μ : Measure ℝ) (r ε : ℝ) where
  good : Set Z
  measurable_good : MeasurableSet good
  base : Z → ℝ
  draw : Z × ℝ → ℝ
  preserving : MeasurePreserving draw (ρ.prod ν) μ
  near : ∀ z ∈ good, ∀ᵐ u ∂ν, dist (r⁻¹*(draw (z,u)-base z)) u ≤ ε
  frozen : ∀ z ∉ good, ∀ u, draw (z,u) = base z

variable {G} {r ε : ℝ} (C : ContextZoom ρ ν μ r ε)

private noncomputable def goodCount (z : ContextVector Z d) (i : Fin s) : ℕ := by
  classical
  exact Fintype.card {j : Fin (d i) // z i j ∈ C.good}

private noncomputable def goodIndex (z : ContextVector Z d) (i : Fin s) :
    Fin (goodCount C z i) ≃ {j : Fin (d i) // z i j ∈ C.good} := by
  classical
  exact (Fintype.equivFin _).symm

private noncomputable def goodEmbedding (z : ContextVector Z d) (i : Fin s) :
    Fin (goodCount C z i) ↪ Fin (d i) := (goodIndex C z i).toEmbedding.trans
  (Function.Embedding.subtype _)

omit [IsProbabilityMeasure ρ] [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
private theorem goodEmbedding_range (z : ContextVector Z d) (i : Fin s) (j : Fin (d i)) :
    j ∈ range (goodEmbedding C z i) ↔ z i j ∈ C.good := by
  constructor
  · rintro ⟨u,rfl⟩
    exact (goodIndex C z i u).property
  · intro h
    exact ⟨(goodIndex C z i).symm ⟨j,h⟩, congrArg Subtype.val ((goodIndex C z i).apply_symm_apply ⟨j,h⟩)⟩

private noncomputable def badCount (z : ContextVector Z d) : ℝ≥0∞ := by
  classical
  exact ∑ i, ∑ j : Fin (d i), if z i j ∈ C.good then 0 else 1

omit [IsProbabilityMeasure ρ] [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
private theorem badCount_eq (z : ContextVector Z d) :
    badCount C z = ∑ i, ((d i-goodCount C z i : ℕ) : ℝ≥0∞) := by
  classical
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_ite, Finset.sum_const_zero, zero_add]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, goodCount,Fintype.card_subtype]
  congr 1
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (d i))))
    (fun j => z i j ∈ C.good)
  simp only [Finset.card_univ,Fintype.card_fin] at h
  omega

omit [IsProbabilityMeasure ρ] [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
private theorem goodCount_le (z : ContextVector Z d) (i : Fin s) : goodCount C z i ≤ d i := by
  classical
  simpa using Fintype.card_le_of_embedding (goodEmbedding C z i)

omit [IsProbabilityMeasure ρ] [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
private theorem badCount_split (z : ContextVector Z d) :
    badCount C z + ↑(∑ i, goodCount C z i) = (↑(∑ i, d i) : ℝ≥0∞) := by
  rw [badCount_eq, Nat.cast_sum,← Finset.sum_add_distrib,Nat.cast_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [← Nat.cast_add, Nat.sub_add_cancel (goodCount_le C z i)]

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
private theorem badCount_measurable : Measurable (badCount C (d := d)) := by
  classical
  apply Finset.measurable_sum
  intro i _
  apply Finset.measurable_sum
  intro j _
  exact measurable_const.piecewise ((iidContext_eval (ρ := ρ) i j).measurable C.measurable_good) measurable_const

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
private theorem badCount_average : (∫⁻ z, badCount C z ∂iidContext ρ d) =
    (↑(∑ i, d i) : ℝ≥0∞) * ρ C.goodᶜ := by
  classical
  unfold badCount
  rw [lintegral_finsetSum]
  · have hf (i : Fin s) : (∫⁻ z : ContextVector Z d, ∑ j : Fin (d i),
        (if z i j ∈ C.good then (0:ℝ≥0∞) else 1) ∂iidContext ρ d) =
        ∑ j : Fin (d i), ∫⁻ z : ContextVector Z d, (if z i j ∈ C.good then (0:ℝ≥0∞) else 1) ∂iidContext ρ d :=
      lintegral_finsetSum _ (fun j _ => measurable_const.piecewise
        ((iidContext_eval (ρ := ρ) i j).measurable C.measurable_good) measurable_const)
    simp_rw [hf]
    have he (i : Fin s) (j : Fin (d i)) :
        (∫⁻ z : ContextVector Z d, if z i j ∈ C.good then (0:ℝ≥0∞) else 1 ∂iidContext ρ d) =
          ρ C.goodᶜ := by
      let E := (fun z : ContextVector Z d => z i j) ⁻¹' C.goodᶜ
      have hp := iidContext_eval (ρ := ρ) i j
      have hc := C.measurable_good.compl
      rw [show (fun z : ContextVector Z d => if z i j ∈ C.good then (0:ℝ≥0∞) else 1) =
        E.indicator 1 by funext z; by_cases h : z i j ∈ C.good <;> simp [E,h],
        lintegral_indicator_one (hp.measurable hc),hp.measure_preimage hc.nullMeasurableSet]
    simp_rw [he,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_sum,Finset.sum_mul]
  · intro i _
    apply Finset.measurable_sum
    intro j _
    exact measurable_const.piecewise ((iidContext_eval (ρ := ρ) i j).measurable C.measurable_good) measurable_const

set_option maxHeartbeats 1000000 in
theorem context_crop_finite (hr : 0 < r) (hε : 0 ≤ ε) {L : Fin n → NNReal} {f : Analog G d b}
    (hL : Gains G L f) {e : ℝ≥0∞} (he : e < 1/2)
    (hsmall : ρ C.goodᶜ + ENNReal.ofReal (r⁻¹^2)*normalizedMSE G μ f ≤ e) :
    ∃ (k : Fin s → ℕ) (F : Analog G k b), Gains G L F ∧
      (∀ i, k i ≤ d i ∧ ((d i-k i : ℕ) : ℝ≥0∞) ≤ e*↑(∑ j, d j)) ∧
      normalizedMSE G ν F ≤ 2*(2*e + 2*(Fintype.card (DemandGate G) : ℝ≥0∞)*
        ENNReal.ofReal ((errorGain G L*ε)^2)) := by
  classical
  let D := (↑(∑ i, d i) : ℝ≥0∞)
  by_cases hD : D = 0
  · refine ⟨d,fun _ _ => 0,fun _ => LipschitzWith.const' _,fun i => ⟨le_rfl,by simp⟩,?_⟩
    have hd (i : Fin s) : d i = 0 := by
      have h : ∑ i, d i = 0 := by simpa [D] using hD
      exact Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)|>.mp h i (Finset.mem_univ i)
    have hzero (x : Source d) : normalizedSquareError G (b := b) (fun _ _ => 0) x = 0 := by
      unfold normalizedSquareError
      let F : Analog G d b := fun _ _ => 0
      have hh : (∑ v : DemandGate G, ∑ j : Fin (outputDim G d b v), ENNReal.ofReal
          ((run G F x v j - wanted G (demandGroup_spec G v) x j)^2)) = 0 := by
        apply Finset.sum_eq_zero
        intro v _
        have hz : outputDim G d b v = 0 := by simp [outputDim,demandGroup_spec G v,hd]
        have : IsEmpty (Fin (outputDim G d b v)) := by rw [hz]; infer_instance
        simp
      rw [hh,mul_zero]
    simp [normalizedMSE,hzero]
  let loss := fun x : Source d => ENNReal.ofReal (r⁻¹^2)*normalizedSquareError G f x
  have hm : Measurable loss := (measurable_normalizedSquareError G f hL).const_mul _
  obtain ⟨z,hz⟩ := select_context_vector C.preserving (fun z => D⁻¹*badCount C z)
    ((badCount_measurable C).const_mul _) loss hm
  rw [lintegral_const_mul _ (badCount_measurable C),badCount_average C,
    ← mul_assoc,ENNReal.inv_mul_cancel hD (by finiteness),one_mul,
    lintegral_const_mul _ (measurable_normalizedSquareError G f hL)] at hz
  have hz' := hz.trans hsmall
  let k := goodCount C z
  let E := goodEmbedding C z
  let K := (↑(∑ i, k i) : ℝ≥0∞)
  have hbad : badCount C z ≤ e*D := by
    have hh := mul_le_mul' (le_rfl (a := D)) ((le_add_right le_rfl).trans hz')
    rw [← mul_assoc,ENNReal.mul_inv_cancel hD (by finiteness),one_mul,mul_comm D e] at hh
    exact hh
  have hhalf : badCount C z ≤ D/2 := hbad.trans (by
    rw [div_eq_mul_inv,← one_div]; exact mul_le_mul' he.le le_rfl |>.trans_eq (mul_comm _ _))
  have hK : D ≤ 2*K := by
    have hsplit : badCount C z + K = D := badCount_split C z
    have hle : D ≤ D/2+K := hsplit.ge.trans (add_le_add hhalf le_rfl)
    have hh : D/2 ≤ K := ENNReal.le_of_add_le_add_left (by finiteness : D/2 ≠ ∞)
      ((ENNReal.add_halves D).le.trans hle)
    rw [← ENNReal.add_halves D,two_mul]
    exact add_le_add hh hh
  have hK0 : K ≠ 0 := fun h => hD (le_antisymm (by simpa [h] using hK) zero_le)
  let a : Source d := fun i j => C.base (z i j)
  let F₀ := recenter G f a r
  have hL₀ := recenter_gains G f a hr hL
  let p (x : Source d) : Source k := fun i j => x i (E i j)
  let raw (x : Source d) : Source d := fun i j => C.draw (z i j,x i j)
  let y (x : Source d) : Source d := r⁻¹ • (raw x-a)
  let F := cropDiagram G E 0 F₀
  refine ⟨k,F,crop_gains G E 0 hL₀,fun i => ⟨goodCount_le C z i,?_⟩,?_⟩
  · exact (Finset.single_le_sum (f := fun i => ((d i-k i : ℕ) : ℝ≥0∞))
      (fun _ _ => zero_le) (Finset.mem_univ i)).trans ((badCount_eq C z).symm.le.trans hbad)
  have hdist : ∀ᵐ x ∂iidSource ν d, dist (y x) (fillSource E 0 (p x)) ≤ ε := by
    have hcoord (i : Fin s) (j : Fin (d i)) : ∀ᵐ x ∂iidSource ν d,
        dist (y x i j) (fillSource E 0 (p x) i j) ≤ ε := by
      by_cases hj : z i j ∈ C.good
      · have hj' := (goodEmbedding_range C z i j).mpr hj
        filter_upwards [(iidContext_eval (ρ := ν) i j).quasiMeasurePreserving.ae (C.near _ hj)] with x hx
        change dist (r⁻¹*(C.draw (z i j,x i j)-a i j)) (fillBlock (E i) 0 (p x i) j) ≤ ε
        unfold fillBlock
        rw [dite_eq_left hj']
        change dist (r⁻¹*(C.draw (z i j,x i j)-a i j)) (x i (E i hj'.choose)) ≤ ε
        rw [hj'.choose_spec]
        exact hx
      · apply Eventually.of_forall
        intro x
        change dist (r⁻¹*(C.draw (z i j,x i j)-a i j)) (fillBlock (E i) 0 (p x i) j) ≤ ε
        rw [C.frozen _ hj,show a i j = C.base (z i j) from rfl,sub_self,mul_zero]
        have hnot : j ∉ range (E i) := fun h => hj ((goodEmbedding_range C z i j).mp h)
        simp [fillBlock,hnot,hε]
    exact (ae_all_iff.mpr fun i => ae_all_iff.mpr (hcoord i)).mono fun x hx =>
      (dist_pi_le_iff hε).mpr fun i => (dist_pi_le_iff hε).mpr (hx i)
  have hraw (x : Source d) : a+r • y x = raw x := by
    dsimp [y]
    rw [smul_smul,mul_inv_cancel₀ hr.ne',one_smul,add_sub_cancel]
  let B : ℝ≥0∞ := 2*(Fintype.card (DemandGate G) : ℝ≥0∞)*ENNReal.ofReal ((errorGain G L*ε)^2)
  have hrange : K⁻¹*D ≤ 2 := by
    calc
      _ ≤ K⁻¹*(2*K) := mul_le_mul_right hK K⁻¹
      _ = _ := by rw [mul_left_comm,ENNReal.inv_mul_cancel hK0 (by finiteness),mul_one]
  have hmeas : Measurable (fun x => loss (raw x)) := hm.comp (Measurable.of_eval fun i =>
    Measurable.of_eval fun j => C.preserving.measurable.comp
      (measurable_const.prodMk ((iidContext_eval (ρ := ν) i j).measurable)))
  unfold normalizedMSE
  rw [← (project_iid (μ := ν) E).map_eq,lintegral_map (measurable_normalizedSquareError G F (crop_gains G E 0 hL₀))
    (project_iid (μ := ν) E).measurable]
  calc
    _ ≤ ∫⁻ x, 2*(2*loss (raw x)+B) ∂iidSource ν d := by
      apply lintegral_mono_ae
      filter_upwards [hdist] with x hx
      have hk : ∑ i, k i ≠ 0 := by simpa [K] using hK0
      have hc := crop_loss G E 0 F₀ (p x) hk
      have hp := pointwise_error G hL₀ hε hx
      rw [recenter_error G f a hr.ne' (y x),hraw] at hp
      exact hc.trans (mul_le_mul' hrange hp)
    _ ≤ _ := by
      rw [lintegral_const_mul _ ((hmeas.const_mul _).add_const B),lintegral_add_right _ measurable_const,
        lintegral_const_mul _ hmeas,lintegral_const]
      simp only [measure_univ,mul_one]
      have hcost : (∫⁻ x, loss (raw x) ∂iidSource ν d) ≤ e := (le_add_left le_rfl).trans hz'
      exact mul_le_mul_right (add_le_add (mul_le_mul_right hcost 2) le_rfl) 2

#print axioms Network.Source.context_crop_finite
end Network.Source
