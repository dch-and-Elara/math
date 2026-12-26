import Gaussian.SenderImprovement
import Receiver.CellPolicy

namespace Journal.Receiver
open Journal.Gaussian Gaussian.Threshold MeasureTheory Set
open scoped ENNReal Topology
set_option maxRecDepth 4096
set_option maxHeartbeats 650000

noncomputable def sourceMode (σ m R : ℝ) (x : Signal 4) : Outcome := by
  classical
  exact if h : ∃ i, x ∈ assigned signalDirection σ (fun _ => m) R i
    then some h.choose else none

theorem sourceMode_iff (σ m R : ℝ) (x : Signal 4) (i : Label) :
    sourceMode σ m R x = some i ↔ x ∈ assigned signalDirection σ (fun _ => m) R i := by
  classical
  unfold sourceMode
  split
  next h =>
    rw [Option.some.injEq]
    refine ⟨fun e => e ▸ h.choose_spec, fun hx => ?_⟩
    by_contra hne
    exact (Set.disjoint_left.mp (assigned_disjoint signalDirection (fun _ => m) σ R hne))
      h.choose_spec hx
  next h => simp only [reduceCtorEq, false_iff]; exact fun hx => h ⟨i,hx⟩

theorem sourceMode_meas (σ m R : ℝ) : Measurable (sourceMode σ m R) := by
  apply measurable_to_countable'
  rintro (_|i)
  · have hh : sourceMode σ m R ⁻¹' {none} =
        (⋃ i, assigned signalDirection σ (fun _ => m) R i)ᶜ := by
      ext x
      simp only [mem_preimage,mem_singleton_iff,mem_compl_iff,mem_iUnion,← sourceMode_iff]
      cases sourceMode σ m R x <;> simp
    rw [hh]
    exact (MeasurableSet.iUnion (fun _ => assigned_measurable ..)).compl
  · have hh : sourceMode σ m R ⁻¹' {some i} = assigned signalDirection σ (fun _ => m) R i :=
      Set.ext fun x => sourceMode_iff σ m R x i
    rw [hh]
    exact assigned_measurable ..

noncomputable def selectedSender (σ m z R α : ℝ) : Sender 4 :=
  plateauSender α (fun _ => height σ R z) (sourceMode σ m R) (sourceMode_meas σ m R)

theorem bornRow_nonneg (m u : Outcome) : 0 ≤ (aliceState m u).trace.re := by
  rw [← bornWeight_row m (greedy []) u]
  exact Finset.sum_nonneg fun v _ => bornWeight_nonneg (greedy_orthogonal _) m u v

noncomputable def expectedEffort (p : Sender 4) (x : Signal 4) :=
  ∑ u : Outcome, (aliceState (p.mode x) u).trace.re * ‖p.action u x - x‖ ^ 2

theorem expectedEffort_nonneg (p : Sender 4) (x : Signal 4) : 0 ≤ expectedEffort p x :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (bornRow_nonneg _ _) (sq_nonneg _)

theorem expectedEffort_eval (σ m z R α : ℝ) (x : Signal 4) :
    expectedEffort (selectedSender σ m z R α) x = ‖α • x - x‖ ^ 2 -
      Cell.activationWeight * ∑ i : Label,
        (assigned signalDirection σ (fun _ => m) R i).indicator
          (fun y => ‖α • y - y‖ ^ 2 - ‖height σ R z • signalDirection i - y‖ ^ 2) x := by
  classical
  unfold expectedEffort
  rw [Fintype.sum_option]
  change (aliceState (sourceMode σ m R x) none).trace.re * ‖α • x - x‖ ^ 2 +
      (∑ i : Label, (aliceState (sourceMode σ m R x) (some i)).trace.re *
        ‖height σ R z • signalDirection i - x‖ ^ 2) = _
  simp only [Set.indicator, ← sourceMode_iff,alice_active_if]
  cases sourceMode σ m R x with
  | none => simp [rho_trace]
  | some j =>
    simp only [alice_inactive, Matrix.trace_sub,Complex.sub_re,rho_trace,Complex.one_re,
      active_trace, Option.some.injEq]
    rw [Finset.sum_eq_single j,Finset.sum_eq_single j]
    · simp only [if_true,active_trace]
      ring
    · intro i _ hi
      simp [Ne.symm hi]
    · simp
    · intro i _ hi
      simp [Ne.symm hi]
    · simp

#print axioms sourceMode_meas
#print axioms expectedEffort_eval
end Journal.Receiver

