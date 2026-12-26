import Fractional.Greedy
import Gaussian.PhysicalLaw

namespace Journal.Fractional

open Journal.Gaussian MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

set_option maxRecDepth 4096
set_option maxHeartbeats 700000

/-- One source input selects at most one possible plateau. The fiber condition
is measurability with the discrete sigma algebra on the outcome labels. -/
structure SourceRule (d n : ℕ) where
  mode : Signal d → Outcome n
  fiber_measurable : ∀ o, MeasurableSet {x | mode x = o}

private noncomputable def regionMode {d n : ℕ} (T : Fin n → Set (Signal d)) (x : Signal d) : Outcome n := by
  classical
  exact if h : ∃ i, x ∈ T i then some h.choose else none

private theorem regionMode_iff {d n : ℕ} (T : Fin n → Set (Signal d))
    (hd : Pairwise (fun i j => Disjoint (T i) (T j))) (x : Signal d) (i : Fin n) :
    regionMode T x = some i ↔ x ∈ T i := by
  classical
  unfold regionMode
  split
  next h =>
    rw [Option.some.injEq]
    refine ⟨fun he => he ▸ h.choose_spec, fun hi => ?_⟩
    by_contra hne
    exact Set.disjoint_left.mp (hd hne) h.choose_spec hi
  next h =>
    refine ⟨fun he => ?_, fun hi => (h ⟨i, hi⟩).elim⟩
    cases he

/-- Instantiate the source rule with the paper's disjoint assigned regions. -/
noncomputable def SourceRule.ofRegions {d n : ℕ} (T : Fin n → Set (Signal d))
    (hm : ∀ i, MeasurableSet (T i)) (hd : Pairwise (fun i j => Disjoint (T i) (T j))) : SourceRule d n where
  mode := regionMode T
  fiber_measurable := by
    rintro (_ | i)
    · have he : {x | regionMode T x = none} = (⋃ i, T i)ᶜ := by
        ext x
        simp only [mem_ofPred_eq, mem_compl_iff, mem_iUnion, ← regionMode_iff T hd]
        cases regionMode T x <;> simp
      rw [he]
      exact (MeasurableSet.iUnion hm).compl
    · have he : {x | regionMode T x = some i} = T i := Set.ext (fun x => regionMode_iff T hd x i)
      rw [he]
      exact hm i

theorem SourceRule.ofRegions_mode {d n : ℕ} (T : Fin n → Set (Signal d))
    (hm : ∀ i, MeasurableSet (T i)) (hd : Pairwise (fun i j => Disjoint (T i) (T j)))
    (x : Signal d) (i : Fin n) : (SourceRule.ofRegions T hm hd).mode x = some i ↔ x ∈ T i :=
  regionMode_iff T hd x i

structure Actions (d n : ℕ) where
  action : Outcome n → Signal d → Signal d
  measurable_action : ∀ o, Measurable (action o)

structure Schedule (d n : ℕ) (w : Weights n) where
  offers : Signal d → Finset (Fin n)
  measurable_offers : Measurable offers
  capacity : ∀ y, load w (offers y) ≤ 1

noncomputable def nearestSchedule {d n : ℕ} (w : Weights n) (center : Fin n → Signal d) (r : ℝ) :
    Schedule d n w where
  offers := nearestOffers w center r
  measurable_offers := nearestOffers_measurable w center r
  capacity := nearestOffers_capacity w center r

noncomputable def jointWeight {d n : ℕ} {w : Weights n} (src : SourceRule d n) (schedule : Schedule d n w)
    (xy : Signal d × Signal d) (u v : Outcome n) : ℝ≥0∞ :=
  ENNReal.ofReal (coupling w (schedule.offers xy.2) (src.mode xy.1) u v)

theorem jointWeight_measurable {d n : ℕ} {w : Weights n} (src : SourceRule d n) (schedule : Schedule d n w)
    (u v : Outcome n) : Measurable (fun xy => jointWeight src schedule xy u v) := by
  classical
  let f (m : Outcome n) (xy : Signal d × Signal d) :=
    ENNReal.ofReal (coupling w (schedule.offers xy.2) m u v)
  let E (m : Outcome n) : Set (Signal d × Signal d) := Prod.fst ⁻¹' {x | src.mode x = m}
  have hf (m : Outcome n) : Measurable (f m) :=
    (measurable_of_countable (fun s => ENNReal.ofReal (coupling w s m u v))).comp
      (schedule.measurable_offers.comp measurable_snd)
  have he (xy : Signal d × Signal d) : jointWeight src schedule xy u v =
      ∑ m : Outcome n, (E m).indicator (f m) xy := by
    rw [Finset.sum_eq_single (src.mode xy.1)]
    · simp [E, f, jointWeight]
    · intro m _ hm
      simp [E, Ne.symm hm]
    · simp
  simp_rw [he]
  exact Finset.measurable_fun_sum _ (fun m _ => (hf m).indicator (measurable_fst (src.fiber_measurable m)))

theorem jointWeight_sender {d n : ℕ} {w : Weights n} (src : SourceRule d n) (schedule : Schedule d n w)
    (x y : Signal d) (u : Outcome n) :
    ∑ v : Outcome n, jointWeight src schedule (x, y) u v = ENNReal.ofReal (senderMass w (src.mode x) u) := by
  unfold jointWeight
  rw [← ENNReal.ofReal_sum_of_nonneg (fun v _ => coupling_nonneg w (schedule.capacity y) _ _ v), coupling_sender]

theorem jointWeight_receiver {d n : ℕ} {w : Weights n} (src : SourceRule d n) (schedule : Schedule d n w)
    (x y : Signal d) (v : Outcome n) :
    ∑ u : Outcome n, jointWeight src schedule (x, y) u v = ENNReal.ofReal (receiverMass w (schedule.offers y) v) := by
  unfold jointWeight
  rw [← ENNReal.ofReal_sum_of_nonneg (fun u _ => coupling_nonneg w (schedule.capacity y) _ u _), coupling_receiver]

theorem jointWeight_matched {d n : ℕ} {w : Weights n} (src : SourceRule d n) (schedule : Schedule d n w)
    {x y : Signal d} {i : Fin n} (hm : src.mode x = some i) (hi : i ∈ schedule.offers y) (v : Outcome n) :
    jointWeight src schedule (x, y) (some i) v = if v = some i then ENNReal.ofReal (w.mass i) else 0 := by
  unfold jointWeight
  rw [hm, coupling_matched w hi]
  split_ifs <;> simp

theorem jointWeight_independent {d n : ℕ} {w : Weights n} (src : SourceRule d n) (schedule : Schedule d n w)
    {x y : Signal d} {i : Fin n} (hm : src.mode x = some i) (hi : i ∉ schedule.offers y) (u v : Outcome n) :
    jointWeight src schedule (x, y) u v =
      ENNReal.ofReal (senderMass w (src.mode x) u) * ENNReal.ofReal (receiverMass w (schedule.offers y) v) := by
  unfold jointWeight
  rw [hm, coupling_independent w hi, ENNReal.ofReal_mul (senderMass_nonneg w _ _)]

/-- Push the finite table forward to physical actions. Coincident actions
automatically collect the mass of all labels producing that action. -/
noncomputable def jointMeasure {d n : ℕ} {w : Weights n} (src : SourceRule d n) (schedule : Schedule d n w)
    (a b : Actions d n) (xy : Signal d × Signal d) : Measure (Signal d × Signal d) :=
  ∑ u : Outcome n, ∑ v : Outcome n, jointWeight src schedule xy u v •
    Measure.dirac (a.action u xy.1, b.action v xy.2)

theorem jointMeasure_apply {d n : ℕ} {w : Weights n} (src : SourceRule d n) (schedule : Schedule d n w)
    (a b : Actions d n) (xy : Signal d × Signal d) {A : Set (Signal d × Signal d)} (hA : MeasurableSet A) :
    jointMeasure src schedule a b xy A = ∑ u : Outcome n, ∑ v : Outcome n,
      A.indicator (fun _ => jointWeight src schedule xy u v) (a.action u xy.1, b.action v xy.2) := by
  classical
  simp only [jointMeasure, _root_.sum_apply, _root_.smul_apply, Measure.dirac_apply' _ hA, smul_eq_mul]
  refine Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun v _ => ?_))
  by_cases h : (a.action u xy.1, b.action v xy.2) ∈ A <;> simp [h]

theorem jointMeasure_measurable {d n : ℕ} {w : Weights n} (src : SourceRule d n) (schedule : Schedule d n w)
    (a b : Actions d n) : Measurable (jointMeasure src schedule a b) := by
  apply Measure.measurable_of_measurable_coe
  intro A hA
  simp_rw [jointMeasure_apply src schedule a b _ hA]
  refine Finset.measurable_fun_sum _ (fun u _ => Finset.measurable_fun_sum _ (fun v _ => ?_))
  let f := fun xy : Signal d × Signal d => (a.action u xy.1, b.action v xy.2)
  have hf : Measurable f := ((a.measurable_action u).comp measurable_fst).prodMk
    ((b.measurable_action v).comp measurable_snd)
  have he (xy : Signal d × Signal d) : A.indicator (fun _ => jointWeight src schedule xy u v) (f xy) =
      (f ⁻¹' A).indicator (fun z => jointWeight src schedule z u v) xy := by
    by_cases h : f xy ∈ A <;> simp [h]
  change Measurable (fun xy => A.indicator (fun _ => jointWeight src schedule xy u v) (f xy))
  simp_rw [he]
  exact (jointWeight_measurable src schedule u v).indicator (hf hA)

instance jointMeasure_probability {d n : ℕ} {w : Weights n} (src : SourceRule d n) (schedule : Schedule d n w)
    (a b : Actions d n) (xy : Signal d × Signal d) : IsProbabilityMeasure (jointMeasure src schedule a b xy) where
  measure_univ := by
    rcases xy with ⟨x, y⟩
    rw [jointMeasure_apply src schedule a b _ MeasurableSet.univ]
    simp only [indicator_univ, jointWeight_sender]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun u _ => senderMass_nonneg w (src.mode x) u), senderMass_total]
    simp

theorem sender_marginal_apply {d n : ℕ} {w : Weights n} (src : SourceRule d n) (schedule : Schedule d n w)
    (a b : Actions d n) (x y : Signal d) {B : Set (Signal d)} (hB : MeasurableSet B) :
    ((jointMeasure src schedule a b (x, y)).map Prod.fst) B = ∑ u : Outcome n,
      B.indicator (fun _ => ENNReal.ofReal (senderMass w (src.mode x) u)) (a.action u x) := by
  rw [Measure.map_apply measurable_fst hB, jointMeasure_apply src schedule a b _ (measurable_fst hB)]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  by_cases h : a.action u x ∈ B
  · simpa [h] using jointWeight_sender src schedule x y u
  · simp [h]

theorem receiver_marginal_apply {d n : ℕ} {w : Weights n} (src : SourceRule d n) (schedule : Schedule d n w)
    (a b : Actions d n) (x y : Signal d) {B : Set (Signal d)} (hB : MeasurableSet B) :
    ((jointMeasure src schedule a b (x, y)).map Prod.snd) B = ∑ v : Outcome n,
      B.indicator (fun _ => ENNReal.ofReal (receiverMass w (schedule.offers y) v)) (b.action v y) := by
  rw [Measure.map_apply measurable_snd hB, jointMeasure_apply src schedule a b _ (measurable_snd hB), Finset.sum_comm]
  refine Finset.sum_congr rfl (fun v _ => ?_)
  by_cases h : b.action v y ∈ B
  · simpa [h] using jointWeight_receiver src schedule x y v
  · simp [h]

noncomputable def policy {d n : ℕ} {w : Weights n} (src : SourceRule d n) (schedule : Schedule d n w)
    (a b : Actions d n) : NonSignalingPolicy d where
  joint := ⟨jointMeasure src schedule a b, jointMeasure_measurable src schedule a b⟩
  probability := ⟨fun xy => jointMeasure_probability src schedule a b xy⟩
  sender_local := by
    intro x y y'
    ext B hB
    change ((jointMeasure src schedule a b (x, y)).map Prod.fst) B =
      ((jointMeasure src schedule a b (x, y')).map Prod.fst) B
    rw [sender_marginal_apply src schedule a b x y hB, sender_marginal_apply src schedule a b x y' hB]
  receiver_local := by
    intro x x' y
    ext B hB
    change ((jointMeasure src schedule a b (x, y)).map Prod.snd) B =
      ((jointMeasure src schedule a b (x', y)).map Prod.snd) B
    rw [receiver_marginal_apply src schedule a b x y hB, receiver_marginal_apply src schedule a b x' y hB]

/-- The default sender is affine, and each activated label sends its fixed plateau. -/
noncomputable def plateauActions {d n : ℕ} (slope : ℝ) (plateau : Fin n → Signal d) : Actions d n where
  action := fun o => match o with
    | none => fun x => slope • x
    | some i => fun _ => plateau i
  measurable_action := by
    intro o
    cases o with
    | none => change Measurable (fun x : Signal d => slope • x); fun_prop
    | some _ => exact measurable_const

/-- Actual nonsignaling strategy using the weighted nearest-first receiver schedule. -/
noncomputable def plateauPolicy {d n : ℕ} (w : Weights n) (src : SourceRule d n) (slope : ℝ)
    (center : Fin n → Signal d) (r : ℝ) (receiver : Actions d n) : NonSignalingPolicy d :=
  policy src (nearestSchedule w center r) (plateauActions slope center) receiver

theorem actualLaw_lintegral {d n : ℕ} (σ : ℝ) {w : Weights n} (src : SourceRule d n)
    (schedule : Schedule d n w) (a b : Actions d n) {f : Transcript d → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ z, f z ∂Journal.Gaussian.actualLaw σ (policy src schedule a b)) =
      ∫⁻ x, ∫⁻ y, ∑ u : Outcome n, ∑ v : Outcome n, jointWeight src schedule (x, y) u v *
        (noiseLikelihood (y - a.action u x) * f ((x, y), (a.action u x, b.action v y)))
        ∂volume ∂sourceLaw d σ := by
  let l : Transcript d → ℝ≥0∞ := fun z => noiseLikelihood (z.1.2 - z.2.1)
  have hl : Measurable l := (noiseLikelihood_measurable d).comp (by fun_prop)
  unfold Journal.Gaussian.actualLaw
  rw [lintegral_withDensity_eq_lintegral_mul _ hl hf, Measure.lintegral_compProd (hl.mul hf),
    lintegral_prod _ (((hl.mul hf).lintegral_kernel_prod_right'
      (κ := (policy src schedule a b).joint)).aemeasurable)]
  refine lintegral_congr (fun x => lintegral_congr (fun y => ?_))
  change (∫⁻ uv, l ((x, y), uv) * f ((x, y), uv) ∂jointMeasure src schedule a b (x, y)) = _
  simp only [jointMeasure, lintegral_finsetSum_measure, lintegral_smul_measure, lintegral_dirac, smul_eq_mul]
  rfl

#print axioms jointWeight_matched
#print axioms jointWeight_independent
#print axioms policy
#print axioms actualLaw_lintegral

end Journal.Fractional
