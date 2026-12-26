import Clipping.Receiver
import Gaussian.QuantumBornKernel
import Mathlib.MeasureTheory.VectorMeasure.Operations

namespace Journal.Gaussian

open MeasureTheory MeasureTheory.VectorMeasure ProbabilityTheory Set
open scoped ENNReal Matrix.Norms.Elementwise

private theorem policy_eq_of_joint_eq {d : ℕ} {p q : NonSignalingPolicy d}
    (h : p.joint = q.joint) : p = q := by
  cases p
  cases q
  cases h
  rfl

private theorem receiver_comp_meas {d : ℕ} (f : Signal d × Signal d → Signal d)
    (hf : Measurable f) (g : Signal d → Signal d) (hg : Measurable g) :
    Measurable (fun y => f (y,g y)) :=
  hf.comp (measurable_id.prodMk hg)

private theorem receiver_section_meas {d : ℕ} (f : Signal d × Signal d → Signal d)
    (hf : Measurable f) (y : Signal d) : Measurable (fun v => f (y,v)) :=
  hf.comp (measurable_prodMk_left (x := y))

private theorem measurable_receiverClip_at {d : ℕ} (B : ℝ) (y : Signal d) :
    Measurable (receiverClip B y) :=
  receiver_section_meas (fun z => receiverClip B z.1 z.2) (measurable_receiverClip B) y

private theorem map_second_meas {d : ℕ} (f : Signal d → Signal d) (hf : Measurable f) :
    Measurable (fun a : Signal d × Signal d => (a.1, f a.2)) :=
  measurable_fst.prodMk (hf.comp measurable_snd)

/-- Receiver clipping in the original deterministic policy class. -/
noncomputable def DeterministicPolicy.clipReceiver {d : ℕ} (p : DeterministicPolicy d)
    (B : ℝ) : DeterministicPolicy d where
  sender := p.sender
  receiver y := receiverClip B y (p.receiver y)
  sender_measurable := p.sender_measurable
  receiver_measurable :=
    receiver_comp_meas (fun z => receiverClip B z.1 z.2) (measurable_receiverClip B) p.receiver p.receiver_measurable

@[simp] theorem DeterministicPolicy.clipReceiver_sender {d : ℕ} (p : DeterministicPolicy d)
    (B : ℝ) : (p.clipReceiver B).sender = p.sender := rfl

@[simp] theorem DeterministicPolicy.clipReceiver_toNonSignaling {d : ℕ}
    (p : DeterministicPolicy d) (B : ℝ) :
    (p.clipReceiver B).toNonSignaling = p.toNonSignaling.clipReceiver B := by
  apply policy_eq_of_joint_eq
  ext xy S hS
  obtain ⟨x, y⟩ := xy
  rw [NonSignalingPolicy.clipReceiver_joint]
  have hf : Measurable (fun a : Signal d × Signal d => (a.1, receiverClip B y a.2)) :=
    map_second_meas (receiverClip B y) (measurable_receiverClip_at B y)
  simp only [DeterministicPolicy.toNonSignaling, Kernel.deterministic_apply]
  rw [Measure.map_dirac' hf]
  rfl

theorem DeterministicPolicy.policyCost_clipReceiver_le {d : ℕ} (p : DeterministicPolicy d)
    (σ t : ℝ) {B : ℝ} (hB : 0 ≤ B) :
    policyCost σ t (p.clipReceiver B).toNonSignaling ≤
      policyCost σ t p.toNonSignaling + 4 * noiseTailSecondMoment (d := d) B := by
  rw [p.clipReceiver_toNonSignaling]
  exact Journal.Gaussian.policyCost_clipReceiver_le σ t p.toNonSignaling hB

theorem DeterministicPolicy.finiteActionMoments_clipReceiver {d : ℕ} (p : DeterministicPolicy d)
    (σ : ℝ) {B : ℝ} (hB : 0 ≤ B) (hp : FiniteActionMoments σ p.toNonSignaling) :
    FiniteActionMoments σ (p.clipReceiver B).toNonSignaling := by
  rw [p.clipReceiver_toNonSignaling]
  exact Journal.Gaussian.finiteActionMoments_clipReceiver σ p.toNonSignaling hB hp

/-- Weak measurability of a matrix-valued measure also applies to
observation-dependent Borel sections. -/
private theorem LocalOperatorMeasure.measurable_section {d n : ℕ} (A : LocalOperatorMeasure d n)
    (s : Set (Signal d × Signal d)) (hs : MeasurableSet s) :
    Measurable (fun y => A.outcome y (Prod.mk y ⁻¹' s)) := by
  classical
  induction s, hs using MeasurableSpace.induction_on_inter generateFrom_prod.symm isPiSystem_prod with
  | empty => simp [VectorMeasure.empty, measurable_const]
  | basic S hS =>
    obtain ⟨a, ha, b, hb, rfl⟩ := hS
    have he (y : Signal d) : Prod.mk y ⁻¹' (a ×ˢ b) = if y ∈ a then b else ∅ := by
      ext v
      by_cases hy : y ∈ a <;> simp [hy]
    simp_rw [he]
    have ht : (fun y => A.outcome y (if y ∈ a then b else ∅)) =
        fun y => if y ∈ a then A.outcome y b else 0 := by
      funext y
      split_ifs <;> simp [VectorMeasure.empty]
    rw [ht]
    exact Measurable.ite ha (A.measurable_eval b hb) measurable_const
  | compl S hS ih =>
    have he (y : Signal d) : A.outcome y (Prod.mk y ⁻¹' Sᶜ) =
        A.outcome y univ - A.outcome y (Prod.mk y ⁻¹' S) := by
      have hm : MeasurableSet (Prod.mk y ⁻¹' S) := measurable_prodMk_left hS
      have h := (A.outcome y).of_union (disjoint_compl_right (a := Prod.mk y ⁻¹' S)) hm hm.compl
      rw [Set.union_compl_self] at h
      rw [Set.preimage_compl, h, add_sub_cancel_left]
    simp_rw [he]
    apply Measurable.of_eval_matrix
    intro i j
    exact ((A.measurable_eval univ MeasurableSet.univ).eval_matrix (i := i) (j := j)).sub
      (ih.eval_matrix (i := i) (j := j))
  | iUnion f hfd hfm ihf =>
    apply Measurable.of_eval_matrix
    intro i j
    have he (y : Signal d) : A.outcome y (Prod.mk y ⁻¹' ⋃ k, f k) i j =
        ∑' k, A.outcome y (Prod.mk y ⁻¹' f k) i j := by
      rw [Set.preimage_iUnion]
      have h := (A.outcome y).m_iUnion (fun k => measurable_prodMk_left (hfm k))
        (fun k l hkl => (hfd hkl).preimage (Prod.mk y))
      change HasSum (fun k (a b : Fin n) => A.outcome y (Prod.mk y ⁻¹' f k) a b)
        (fun (a b : Fin n) => A.outcome y (⋃ k, Prod.mk y ⁻¹' f k) a b) at h
      exact ((Pi.hasSum.mp ((Pi.hasSum.mp h) i)) j).tsum_eq.symm
    simp_rw [he]
    exact Measurable.tsum (fun k => (ihf k).eval_matrix (i := i) (j := j))

/-- Push forward the receiver POVM observation by observation. -/
noncomputable def LocalOperatorMeasure.clipReceiver {d n : ℕ} (A : LocalOperatorMeasure d n)
    (B : ℝ) : LocalOperatorMeasure d n where
  outcome y := (A.outcome y).map (receiverClip B y)
  positive y s hs := by
    rw [VectorMeasure.map_apply _ (measurable_receiverClip_at B y) hs]
    exact A.positive y _ (measurable_receiverClip_at B y hs)
  measurable_eval s hs := by
    have he (y : Signal d) :
        ((A.outcome y).map (receiverClip B y)) s =
          A.outcome y (Prod.mk y ⁻¹' ((fun z : Signal d × Signal d => receiverClip B z.1 z.2) ⁻¹' s)) :=
      VectorMeasure.map_apply _ (measurable_receiverClip_at B y) hs
    simp_rw [he]
    exact A.measurable_section _ (measurable_receiverClip B hs)

theorem LocalOperatorMeasure.clipReceiver_apply {d n : ℕ} (A : LocalOperatorMeasure d n)
    (B : ℝ) (y : Signal d) {s : Set (Signal d)} (hs : MeasurableSet s) :
    (A.clipReceiver B).outcome y s = A.outcome y (receiverClip B y ⁻¹' s) :=
  VectorMeasure.map_apply _ (measurable_receiverClip_at B y) hs

/-- Finite quantum clipping keeps the same matrix size, density operator
and sender assemblage, and pushes forward Bob's POVM by the local map. -/
noncomputable def FiniteQuantumPolicy.clipReceiver {d n : ℕ} (p : FiniteQuantumPolicy d n)
    (B : ℝ) : FiniteQuantumPolicy d n where
  rho := p.rho
  rho_positive := p.rho_positive
  rho_trace := p.rho_trace
  alice := p.alice
  bob := p.bob.clipReceiver B
  alice_total := p.alice_total
  bob_total y := by
    rw [p.bob.clipReceiver_apply B y MeasurableSet.univ, Set.preimage_univ, p.bob_total]
  joint := (p.toNonSignaling.clipReceiver B).joint
  born_rectangle x y s t hs ht := by
    change (p.toNonSignaling.clipReceiver B).joint (x, y) (s ×ˢ t) =
      ENNReal.ofReal ((p.alice.outcome x s * (p.bob.clipReceiver B).outcome y t).trace.re)
    have hf : Measurable (fun a : Signal d × Signal d => (a.1, receiverClip B y a.2)) :=
      map_second_meas (receiverClip B y) (measurable_receiverClip_at B y)
    rw [p.toNonSignaling.clipReceiver_joint, Measure.map_apply hf (hs.prod ht),
      p.bob.clipReceiver_apply B y ht]
    change p.joint (x, y) (s ×ˢ (receiverClip B y ⁻¹' t)) = _
    exact p.born_rectangle x y s _ hs (measurable_receiverClip_at B y ht)

@[simp] theorem FiniteQuantumPolicy.clipReceiver_rho {d n : ℕ}
    (p : FiniteQuantumPolicy d n) (B : ℝ) : (p.clipReceiver B).rho = p.rho := rfl

@[simp] theorem FiniteQuantumPolicy.clipReceiver_alice {d n : ℕ}
    (p : FiniteQuantumPolicy d n) (B : ℝ) : (p.clipReceiver B).alice = p.alice := rfl

@[simp] theorem FiniteQuantumPolicy.clipReceiver_toNonSignaling {d n : ℕ}
    (p : FiniteQuantumPolicy d n) (B : ℝ) :
    (p.clipReceiver B).toNonSignaling = p.toNonSignaling.clipReceiver B :=
  policy_eq_of_joint_eq rfl

theorem FiniteQuantumPolicy.policyCost_clipReceiver_le {d n : ℕ} (p : FiniteQuantumPolicy d n)
    (σ t : ℝ) {B : ℝ} (hB : 0 ≤ B) :
    policyCost σ t (p.clipReceiver B).toNonSignaling ≤
      policyCost σ t p.toNonSignaling + 4 * noiseTailSecondMoment (d := d) B := by
  rw [p.clipReceiver_toNonSignaling]
  exact Journal.Gaussian.policyCost_clipReceiver_le σ t p.toNonSignaling hB

theorem FiniteQuantumPolicy.finiteActionMoments_clipReceiver {d n : ℕ} (p : FiniteQuantumPolicy d n)
    (σ : ℝ) {B : ℝ} (hB : 0 ≤ B) (hp : FiniteActionMoments σ p.toNonSignaling) :
    FiniteActionMoments σ (p.clipReceiver B).toNonSignaling := by
  rw [p.clipReceiver_toNonSignaling]
  exact Journal.Gaussian.finiteActionMoments_clipReceiver σ p.toNonSignaling hB hp

#print axioms DeterministicPolicy.clipReceiver_toNonSignaling
#print axioms DeterministicPolicy.policyCost_clipReceiver_le
#print axioms DeterministicPolicy.finiteActionMoments_clipReceiver
#print axioms FiniteQuantumPolicy.clipReceiver
#print axioms FiniteQuantumPolicy.clipReceiver_rho
#print axioms FiniteQuantumPolicy.clipReceiver_toNonSignaling
#print axioms FiniteQuantumPolicy.policyCost_clipReceiver_le
#print axioms FiniteQuantumPolicy.finiteActionMoments_clipReceiver

end Journal.Gaussian
