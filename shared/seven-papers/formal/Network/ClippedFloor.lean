import Network.ClippedBoxes

namespace Network.Language
open Set MeasureTheory
open scoped NNReal
noncomputable section
set_option maxHeartbeats 900000

variable {s n m : ℕ} {G : Topology s n} {L : SourceLayout G}
  {d : Fin s → ℕ} {b : Fin n → ℕ} {D : FormatDefinability}
  {U : Boxes D G d b}

abbrev GateRetractions (U : Boxes D G d b) (L : SourceLayout G) :=
  ∀ v, L.origin v = none → GateRetraction D (U.A v)

/-- Source wires bypass the gate maps and are left unchanged. -/
def clipAnalog (R : GateRetractions U L) (f : Analog G d b) : Analog G d b :=
  fun v p => if h : L.origin v = none then f v ((R v h).clip p) else f v p

theorem clipAnalog_fixed (R : GateRetractions U L) {f : Block m → Analog G d b}
    (hf : Fixed G L D f) : Fixed G L D (fun p => clipAnalog R (f p)) := by
  intro v hv
  have h : D.Map (fun z : Block m × Port G d b v => (z.1,(R v hv).clip z.2)) :=
    D.pair D.fst (D.comp D.snd (R v hv).definable)
  simpa only [Function.comp_def,clipAnalog,dite_eq_left hv] using D.comp h (hf v hv)

theorem clipAnalog_lip (R : GateRetractions U L) {f : Analog G d b} (ok : Good U L f)
    (v : Fin n) (hv : L.origin v = none) : LipschitzWith (U.gain v) (clipAnalog R f v) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [clipAnalog,dite_eq_left hv]
  refine ((ok v hv).1.dist_le_mul _ ((R v hv).lands x) _ ((R v hv).lands y)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (NNReal.coe_nonneg _)
  simpa only [NNReal.coe_one,one_mul] using (R v hv).lipschitz.dist_le_mul x y

theorem clipAnalog_range (R : GateRetractions U L) {f : Analog G d b} (ok : Good U L f)
    (v : Fin n) (hv : L.origin v = none) (p : Port G d b v) : clipAnalog R f v p ∈ U.B v := by
  simpa only [clipAnalog,dite_eq_left hv] using (ok v hv).2 ((R v hv).lands p)

/-- At an original admissible execution, equality at all earlier wires
forces the same authorized port at this gate, where the retraction is the identity. -/
theorem clipAnalog_run (R : GateRetractions U L) (f : Analog G d b) (z : Tuples G L d b)
    (inside : ∀ v, L.origin v = none → atPort G L f z v ∈ U.A v) (v : Fin n) :
    formatGraphRun G L (clipAnalog R f) z v = formatGraphRun G L f z v := by
  by_cases hv : L.origin v = none
  · have hp : atPort G L (clipAnalog R f) z v = atPort G L f z v :=
      Prod.ext rfl (funext fun w => clipAnalog_run R f z inside w.val)
    have step (g : Analog G d b) : formatGraphRun G L g z v = g v (atPort G L g z v) := by
      rw [formatGraphRun,dite_eq_left hv]
      rfl
    rw [step,step,hp,clipAnalog,dite_eq_left hv,(R v hv).fixes (inside v hv)]
    rfl
  · rw [formatGraphRun,dite_eq_right hv,formatGraphRun,dite_eq_right hv]
termination_by v.val
decreasing_by exact G.earlier v w w.property

theorem clipAnalog_loss (R : GateRetractions U L) (f : Analog G d b) (z : Tuples G L d b)
    (inside : ∀ v, L.origin v = none → atPort G L f z v ∈ U.A v) :
    formatGraphLoss G L (clipAnalog R f) z = formatGraphLoss G L f z := by
  unfold formatGraphLoss
  apply Finset.sum_congr rfl
  intro v _
  have hr : formatGraphResidual G L (clipAnalog R f) z v = formatGraphResidual G L f z v := by
    unfold formatGraphResidual
    split
    · rw [clipAnalog_run R f z inside v]
    · rfl
  rw [hr]

def uniformPort (c : ℝ) (v : Fin n) : Port G d b v :=
  (fun _ _ => c,fun _ _ => c)

/-- Each coordinate of the enlarged port domain is in `[-c,c]`. Its
compactness and definability are independent of the parameter and trajectory. -/
def enlargedBoxes {S : Signature} (M : Interprets S D) (U : Boxes D G d b) (c : ℝ) (hc : 0 ≤ c) :
    Boxes D G d b where
  A v := Icc (uniformPort (-c) v) (uniformPort c v)
  B := U.B
  gain := U.gain
  definable v := portIcc_definable M _ _
  domain _ := isCompact_Icc
  nonempty v := by
    have h : -c ≤ c := by linarith
    exact nonempty_Icc.mpr ⟨fun _ _ => h,fun _ _ => h⟩
  range := U.range
  compactness := U.compactness
  limits := U.limits

private theorem bounded_port {c : ℝ} {v : Fin n} (p : Port G d b v)
    (hx : ∀ i, ‖p.1 i‖ ≤ c) (hy : ∀ w, ‖p.2 w‖ ≤ c) :
    p ∈ Icc (uniformPort (-c) v) (uniformPort c v) := by
  have raw (i : G.raw v) (j : Fin (d i.val)) : |p.1 i j| ≤ c := by
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm (p.1 i) j).trans (hx i)
  have wire (i : G.incoming v) (j : Fin (outputDim G d b i.val)) : |p.2 i j| ≤ c := by
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm (p.2 i) j).trans (hy i)
  exact ⟨⟨fun i j => (abs_le.mp (raw i j)).1,fun i j => (abs_le.mp (wire i j)).1⟩,
    ⟨fun i j => (abs_le.mp (raw i j)).2,fun i j => (abs_le.mp (wire i j)).2⟩⟩

variable {X : Type} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  {A : Type} {S : Signature}

omit [MeasurableSpace X] [BorelSpace X] in
/-- The enlarged domains contain the original domains and every port of every
clipped execution on the graph embedding. -/
theorem clipped_uniform_boxes (M : Interprets S D) (R : GateRetractions U L)
    (embed : X → Tuples G L d b) (hem : Continuous embed) :
    ∃ V : Boxes D G d b, (∀ v, U.A v ⊆ V.A v) ∧ ∀ f : Analog G d b, Good U L f →
      Good V L (clipAnalog R f) ∧ ∀ x v, atPort G L (clipAnalog R f) (embed x) v ∈ V.A v := by
  obtain ⟨a, ha⟩ := (isCompact_range hem).isBounded.exists_norm_le
  choose t ht using fun v => (U.range v).isBounded.exists_norm_le
  choose u hu using fun v => (U.domain v).isBounded.exists_norm_le
  let c := |a| + ∑ v, (|t v| + |u v|)
  have hnonneg (v : Fin n) : 0 ≤ |t v| + |u v| := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hsum := Finset.sum_nonneg (s := Finset.univ) fun v _ => hnonneg v
  have hc : 0 ≤ c := add_nonneg (abs_nonneg _) hsum
  have he (x : X) : ‖embed x‖ ≤ c :=
    (ha _ (mem_range_self x)).trans ((le_abs_self a).trans (le_add_of_nonneg_right hsum))
  have hterm (v : Fin n) : |t v| + |u v| ≤ c :=
    (Finset.single_le_sum (fun w _ => hnonneg w) (Finset.mem_univ v)).trans
      (le_add_of_nonneg_left (abs_nonneg _))
  have hb (v : Fin n) : t v ≤ c :=
    (le_abs_self _).trans ((le_add_of_nonneg_right (abs_nonneg _)).trans (hterm v))
  have hdom (v : Fin n) : u v ≤ c :=
    (le_abs_self _).trans ((le_add_of_nonneg_left (abs_nonneg _)).trans (hterm v))
  refine ⟨enlargedBoxes M U c hc,?_,fun f ok => ⟨?_,?_⟩⟩
  · intro v p hp
    have hp' : ‖p‖ ≤ c := (hu v p hp).trans (hdom v)
    exact bounded_port p
      (fun i => (norm_le_pi_norm _ i).trans ((norm_fst_le _).trans hp'))
      (fun w => (norm_le_pi_norm _ w).trans ((norm_snd_le _).trans hp'))
  · intro v hv
    exact ⟨(clipAnalog_lip R ok v hv).lipschitzOnWith,fun p _ => clipAnalog_range R ok v hv p⟩
  · intro x v
    apply bounded_port (atPort G L (clipAnalog R f) (embed x) v)
    · intro i
      exact (norm_fst_le _).trans ((norm_le_pi_norm _ i.val).trans (he x))
    · intro w
      change ‖formatGraphRun G L (clipAnalog R f) (embed x) w.val‖ ≤ c
      by_cases hw : L.origin w.val = none
      · rw [formatGraphRun,dite_eq_left hw]
        exact (ht w.val _ (clipAnalog_range R ok w.val hw _)).trans (hb w.val)
      · rw [formatGraphRun,dite_eq_right hw]
        let j := Option.ne_none_iff_exists'.mp hw
        change ‖(embed x j.choose).2 ⟨w.val,j.choose_spec⟩‖ ≤ c
        exact (norm_le_pi_norm _ _).trans ((norm_snd_le _).trans ((norm_le_pi_norm _ _).trans (he x)))

theorem error_floor_ae_of_retractions (M : Interprets S D) (C : Cells D G L d b) (coh : Consistent C)
    (R : GateRetractions U L) (embed : X → Tuples G L d b) (hem : Continuous embed)
    (ρ : (i : Fin s) → ProbabilityMeasure (Block (d i)))
    (rich : ∀ i E, (C.dim i).productDef id E → (C.dim i).productDim id E < d i →
      (ρ i).toMeasure Eᶜ ≠ 0)
    (μ : A → ProbabilityMeasure X) (prod : ∀ a, Independent embed ρ (μ a))
    (f : Block m → Analog G d b) (hf : Fixed G L D f) (θ : A → Block m)
    (ok : ∀ a, Good U L (f (θ a)))
    (inside : ∀ a, ∀ᵐ x ∂(μ a : Measure X),
      ∀ v, L.origin v = none → atPort G L (f (θ a)) (embed x) v ∈ U.A v)
    (hn : Infeasible G d b) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ a, ε ≤ ∫ x, formatGraphLoss G L (f (θ a)) (embed x) ∂(μ a : Measure X) := by
  obtain ⟨V,_,hV⟩ := clipped_uniform_boxes M R embed hem
  obtain ⟨ε,hε,h⟩ := error_floor C coh V embed hem ρ rich μ prod
    (fun p => clipAnalog R (f p)) (clipAnalog_fixed R hf) θ
    (fun a => (hV _ (ok a)).1) (fun a => (hV _ (ok a)).2) hn
  refine ⟨ε,hε,fun a => (h a).trans_eq (integral_congr_ae ?_)⟩
  exact (inside a).mono fun x hx => clipAnalog_loss R (f (θ a)) (embed x) hx

theorem program_error_floor_ae_of_retractions (M : Interprets S D) (C : Cells D G L d b) (coh : Consistent C)
    (R : GateRetractions U L) (embed : X → Tuples G L d b) (hem : Continuous embed)
    (ρ : (i : Fin s) → ProbabilityMeasure (Block (d i)))
    (rich : ∀ i E, (C.dim i).productDef id E → (C.dim i).productDim id E < d i →
      (ρ i).toMeasure Eᶜ ≠ 0)
    (μ : A → ProbabilityMeasure X) (prod : ∀ a, Independent embed ρ (μ a))
    (f : Block m → Analog G d b) (hf : Program S L f) (θ : A → Block m)
    (ok : ∀ a, Good U L (f (θ a)))
    (inside : ∀ a, ∀ᵐ x ∂(μ a : Measure X),
      ∀ v, L.origin v = none → atPort G L (f (θ a)) (embed x) v ∈ U.A v)
    (hn : Infeasible G d b) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ a, ε ≤ ∫ x, formatGraphLoss G L (f (θ a)) (embed x) ∂(μ a : Measure X) :=
  error_floor_ae_of_retractions M C coh R embed hem ρ rich μ prod f (fixed M hf) θ ok inside hn

/-- The box form recovers the retractions from the actual endpoints.
Nonemptiness of the original gate domains gives their endpoint order. -/
theorem program_error_floor_ae (M : Interprets S D) (C : Cells D G L d b) (coh : Consistent C)
    (U : Boxes D G d b)
    (box : ∀ v, L.origin v = none → ∃ lo hi : Port G d b v, U.A v = Icc lo hi)
    (embed : X → Tuples G L d b) (hem : Continuous embed)
    (ρ : (i : Fin s) → ProbabilityMeasure (Block (d i)))
    (rich : ∀ i E, (C.dim i).productDef id E → (C.dim i).productDim id E < d i →
      (ρ i).toMeasure Eᶜ ≠ 0)
    (μ : A → ProbabilityMeasure X) (prod : ∀ a, Independent embed ρ (μ a))
    (f : Block m → Analog G d b) (hf : Program S L f) (θ : A → Block m)
    (ok : ∀ a, Good U L (f (θ a)))
    (inside : ∀ a, ∀ᵐ x ∂(μ a : Measure X),
      ∀ v, L.origin v = none → atPort G L (f (θ a)) (embed x) v ∈ U.A v)
    (hn : Infeasible G d b) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ a, ε ≤ ∫ x, formatGraphLoss G L (f (θ a)) (embed x) ∂(μ a : Measure X) := by
  choose lo hi he using box
  let R : GateRetractions U L := fun v hv => by
    have h : lo v hv ≤ hi v hv := nonempty_Icc.mp (he v hv ▸ U.nonempty v)
    rw [he v hv]
    exact portRetraction M _ _ h
  exact program_error_floor_ae_of_retractions M C coh R embed hem ρ rich μ prod f hf θ ok inside hn

end
#print axioms clipAnalog_run
#print axioms clipped_uniform_boxes
#print axioms program_error_floor_ae
end Network.Language
