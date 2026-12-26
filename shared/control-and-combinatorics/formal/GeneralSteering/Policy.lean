import GeneralSteering.Weights
import Gaussian.QuantumBornKernel

namespace Journal.GeneralSteering

open Journal.Gaussian MeasureTheory MeasureTheory.VectorMeasure ProbabilityTheory Set Matrix
open scoped BigOperators ENNReal ComplexOrder Matrix Matrix.Norms.Elementwise

variable {d n N : ℕ}

/-- Distinct latent outcomes may be mapped to the same physical action. -/
structure LocalActions (d N : ℕ) where
  action : Outcome N → Signal d → Signal d
  measurable_action : ∀ o, Measurable (action o)

structure Sender (d N : ℕ) extends LocalActions d N where
  mode : Signal d → Outcome N
  measurable_mode : Measurable mode

private noncomputable def atoms (act : LocalActions d N)
    (coeff : Signal d → Outcome N → QuantumMatrix n) (x : Signal d) :
    VectorMeasure (Signal d) (QuantumMatrix n) :=
  ∑ o : Outcome N, VectorMeasure.dirac (act.action o x) (coeff x o)

private theorem atoms_apply (act : LocalActions d N)
    (coeff : Signal d → Outcome N → QuantumMatrix n) (x : Signal d)
    {A : Set (Signal d)} (hA : MeasurableSet A) :
    atoms act coeff x A = ∑ o : Outcome N, A.indicator (fun _ => coeff x o) (act.action o x) := by
  classical
  unfold atoms
  induction (Finset.univ : Finset (Outcome N)) using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj, add_apply, ih]
    by_cases hm : act.action j x ∈ A <;> simp [hm, hA]

private noncomputable def atomicOperator (act : LocalActions d N)
    (coeff : Signal d → Outcome N → QuantumMatrix n) (hp : ∀ x o, (coeff x o).PosSemidef)
    (hm : ∀ o, Measurable (fun x => coeff x o)) : LocalOperatorMeasure d n where
  outcome := atoms act coeff
  positive := by
    intro x A hA
    rw [atoms_apply act coeff x hA]
    apply Matrix.posSemidef_sum
    intro i _
    by_cases hi : act.action i x ∈ A
    · simpa [hi] using hp x i
    · simpa [hi] using (Matrix.PosSemidef.zero : (0 : QuantumMatrix n).PosSemidef)
  measurable_eval := by
    intro A hA
    simp_rw [atoms_apply act coeff _ hA]
    apply Measurable.of_eval_matrix
    intro i j
    simp only [Matrix.sum_apply]
    apply Finset.measurable_fun_sum
    intro o _
    have he (x : Signal d) : (A.indicator (fun _ => coeff x o) (act.action o x)) i j =
        ((act.action o) ⁻¹' A).indicator (fun v => coeff v o i j) x := by
      by_cases h : act.action o x ∈ A <;> simp [h]
    simp_rw [he]
    exact ((hm o).eval_matrix (i := i) (j := j)).indicator (act.measurable_action o hA)

variable (D : SteeringData n N)

noncomputable def measurements (sender : Sender d N) (offers : OfferSchedule D (Signal d))
    (receiver : LocalActions d N) : FiniteQuantumMeasurements d n where
  rho := D.rho
  rho_positive := D.rho_positive
  rho_trace := D.rho_trace
  alice := atomicOperator sender.toLocalActions (fun x => aliceState D (sender.mode x))
    (fun x => aliceState_positive D (sender.mode x))
    (fun o => (measurable_of_countable (fun m => aliceState D m o)).comp sender.measurable_mode)
  bob := atomicOperator receiver (fun y => bobEffect D (offers.labels y))
    (fun y => bobEffect_positive D (offers.orthogonal y))
    (fun o => (measurable_of_countable (fun s => bobEffect D s o)).comp offers.measurable_labels)
  alice_total := by
    intro x
    change atoms sender.toLocalActions (fun z => aliceState D (sender.mode z)) x univ = D.rho
    rw [atoms_apply _ _ _ MeasurableSet.univ]
    simp only [Set.indicator_univ, aliceState_total]
  bob_total := by
    intro y
    change atoms receiver (fun z => bobEffect D (offers.labels z)) y univ = 1
    rw [atoms_apply _ _ _ MeasurableSet.univ]
    simp only [Set.indicator_univ, bobEffect_total]

/-- The original finite quantum model, with arbitrary matrix size and
Borel actions obtained by pushforward from the finite labels. -/
noncomputable def policy (sender : Sender d N) (offers : OfferSchedule D (Signal d))
    (receiver : LocalActions d N) : FiniteQuantumPolicy d n :=
  (measurements D sender offers receiver).toPolicy

@[simp] theorem policy_rho (sender : Sender d N) (offers : OfferSchedule D (Signal d))
    (receiver : LocalActions d N) : (policy D sender offers receiver).rho = D.rho := rfl

theorem alice_eval (sender : Sender d N) (offers : OfferSchedule D (Signal d))
    (receiver : LocalActions d N) (x : Signal d) {A : Set (Signal d)} (hA : MeasurableSet A) :
    (policy D sender offers receiver).alice.outcome x A =
      ∑ o : Outcome N, A.indicator (fun _ => aliceState D (sender.mode x) o) (sender.action o x) := by
  change atoms sender.toLocalActions (fun z => aliceState D (sender.mode z)) x A = _
  exact atoms_apply sender.toLocalActions (fun z => aliceState D (sender.mode z)) x hA

theorem bob_eval (sender : Sender d N) (offers : OfferSchedule D (Signal d))
    (receiver : LocalActions d N) (y : Signal d) {B : Set (Signal d)} (hB : MeasurableSet B) :
    (policy D sender offers receiver).bob.outcome y B =
      ∑ o : Outcome N, B.indicator (fun _ => bobEffect D (offers.labels y) o) (receiver.action o y) := by
  change atoms receiver (fun z => bobEffect D (offers.labels z)) y B = _
  exact atoms_apply receiver (fun z => bobEffect D (offers.labels z)) y hB

theorem measurable_bornWeight (sender : Sender d N) (offers : OfferSchedule D (Signal d))
    (a b : Outcome N) : Measurable (fun xy : Signal d × Signal d =>
      bornWeight D (sender.mode xy.1) (offers.labels xy.2) a b) := by
  have h : Measurable (fun xy : Signal d × Signal d => (sender.mode xy.1, offers.labels xy.2)) :=
    (sender.measurable_mode.comp measurable_fst).prodMk
      (offers.measurable_labels.comp measurable_snd)
  let g (z : Outcome N × Finset (Fin N)) := bornWeight D z.1 z.2 a b
  have hg : Measurable g := measurable_of_countable g
  change Measurable (g ∘ (fun xy : Signal d × Signal d => (sender.mode xy.1, offers.labels xy.2)))
  exact hg.comp h

private theorem born_sum_expand (A B : Outcome N → QuantumMatrix n) :
    ((∑ u, A u) * ∑ v, B v).trace.re = ∑ u, ∑ v, (A u * B v).trace.re := by
  rw [Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro u _
  rw [Finset.mul_sum, Matrix.trace_sum, Complex.re_sum]

/-- The operator-valued Born kernel on actions is the pushforward of
the finite labelled Born law, including coincident action values. -/
theorem joint_atoms (sender : Sender d N) (offers : OfferSchedule D (Signal d))
    (receiver : LocalActions d N) (x y : Signal d) :
    (policy D sender offers receiver).joint (x, y) =
      ∑ u : Outcome N, ∑ v : Outcome N,
        ENNReal.ofReal (bornWeight D (sender.mode x) (offers.labels y) u v) •
          Measure.dirac (sender.action u x, receiver.action v y) := by
  classical
  apply Measure.ext_prod
  intro A B hA hB
  rw [(policy D sender offers receiver).born_rectangle x y A B hA hB,
    alice_eval D sender offers receiver x hA, bob_eval D sender offers receiver y hB, born_sum_expand]
  have hnonneg (u v : Outcome N) :
      0 ≤ (A.indicator (fun _ => aliceState D (sender.mode x) u) (sender.action u x) *
        B.indicator (fun _ => bobEffect D (offers.labels y) v) (receiver.action v y)).trace.re := by
    by_cases hu : sender.action u x ∈ A <;> by_cases hv : receiver.action v y ∈ B
    · simpa [hu, hv, bornWeight] using bornWeight_nonneg D (offers.orthogonal y) (sender.mode x) u v
    all_goals simp [hu, hv]
  rw [ENNReal.ofReal_sum_of_nonneg (fun u _ => Finset.sum_nonneg (fun v _ => hnonneg u v))]
  simp only [_root_.sum_apply]
  apply Finset.sum_congr rfl
  intro u _
  rw [ENNReal.ofReal_sum_of_nonneg (fun v _ => hnonneg u v)]
  apply Finset.sum_congr rfl
  intro v _
  rw [_root_.smul_apply, Measure.dirac_apply' _ (hA.prod hB)]
  by_cases hu : sender.action u x ∈ A <;> by_cases hv : receiver.action v y ∈ B <;>
    simp [hu, hv, bornWeight, smul_eq_mul]

/-- Integration under the original physical law uses the labelled Born
weights and evaluates the channel likelihood at the actual sender action. -/
theorem actualLaw_lintegral (σ : ℝ) (sender : Sender d N)
    (offers : OfferSchedule D (Signal d)) (receiver : LocalActions d N)
    {f : Transcript d → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ z, f z ∂Journal.Gaussian.actualLaw σ (policy D sender offers receiver).toNonSignaling) =
      ∫⁻ x, ∫⁻ y, ∑ u : Outcome N, ∑ v : Outcome N,
        ENNReal.ofReal (bornWeight D (sender.mode x) (offers.labels y) u v) *
          (noiseLikelihood (y - sender.action u x) *
            f ((x, y), (sender.action u x, receiver.action v y))) ∂volume ∂sourceLaw d σ := by
  let l : Transcript d → ℝ≥0∞ := fun z => noiseLikelihood (z.1.2 - z.2.1)
  have hl : Measurable l := (noiseLikelihood_measurable d).comp (by fun_prop)
  unfold Journal.Gaussian.actualLaw
  rw [lintegral_withDensity_eq_lintegral_mul _ hl hf,
    Measure.lintegral_compProd (hl.mul hf),
    lintegral_prod _ (((hl.mul hf).lintegral_kernel_prod_right'
      (κ := (policy D sender offers receiver).toNonSignaling.joint)).aemeasurable)]
  refine lintegral_congr (fun x => lintegral_congr (fun y => ?_))
  change (∫⁻ uv, l ((x, y), uv) * f ((x, y), uv) ∂(policy D sender offers receiver).joint (x, y)) = _
  rw [joint_atoms]
  simp only [lintegral_finsetSum_measure, lintegral_smul_measure, lintegral_dirac, smul_eq_mul]
  rfl

#print axioms measurements
#print axioms policy
#print axioms measurable_bornWeight
#print axioms joint_atoms
#print axioms actualLaw_lintegral

end Journal.GeneralSteering
