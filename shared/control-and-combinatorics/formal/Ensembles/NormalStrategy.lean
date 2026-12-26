import Ensembles.NormalEnsemble
import Ensembles.TensorCompression
import Ensembles.ActionTruncation
import Ensembles.FiniteTensorBorn

namespace Journal.Gaussian

open MeasureTheory ProbabilityTheory Set UniformSpace
open scoped TensorProduct InnerProductSpace ENNReal Function

/-- A local Hilbert space of unrestricted dimension. -/
structure LocalHilbertSpace where
  carrier : Type
  [normed : NormedAddCommGroup carrier]
  [inner : InnerProductSpace ℂ carrier]
  [complete : CompleteSpace carrier]

attribute [instance] LocalHilbertSpace.normed LocalHilbertSpace.inner LocalHilbertSpace.complete

noncomputable def completedEffect {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] (A : H →L[ℂ] H) (B : K →L[ℂ] K) :
    TensorHilbert H K →L[ℂ] TensorHilbert H K :=
  (TensorProduct.mapL A B).completion

/-- A normal tensor-ensemble strategy with its Born law on all Borel rectangles. -/
structure NormalTensorPolicy (d : ℕ) where
  leftSpace : LocalHilbertSpace
  rightSpace : LocalHilbertSpace
  state : NormalTensorEnsemble leftSpace.carrier rightSpace.carrier
  alice : WeakLocalPOVM d leftSpace.carrier
  bob : WeakLocalPOVM d rightSpace.carrier
  toNonSignaling : NonSignalingPolicy d
  born_rectangle : ∀ x y s t, MeasurableSet s → MeasurableSet t →
    toNonSignaling.joint (x, y) (s ×ˢ t) =
      ENNReal.ofReal (ensembleExpectation state.weight state.ket
        (completedEffect (alice.effect x s) (bob.effect y t))).re

noncomputable def normalTensorValue (d : ℕ) (σ t : ℝ) : ℝ≥0∞ :=
  ⨅ p : {p : NormalTensorPolicy d // FiniteActionMoments σ p.toNonSignaling},
    policyCost σ t p.1.toNonSignaling

/-- The desired equality of infima from §1. -/
def NormalFiniteInfimumTarget : Prop :=
  ∀ (d : ℕ) (σ t : ℝ), 0 < t → normalTensorValue d σ t = quantumValue d σ t

noncomputable def WeakLocalPOVM.mapOutcome {d : ℕ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (P : WeakLocalPOVM d H) (f : Signal d → Signal d)
    (hf : Measurable f) : WeakLocalPOVM d H := by
  classical
  refine
    { effect := fun x s => if MeasurableSet s then P.effect x (f ⁻¹' s) else 0
      empty := ?_
      nonmeasurable := ?_
      total := ?_
      positive := ?_
      weak_iUnion := ?_
      weak_measurable := ?_ }
  · intro x
    simp [P.empty]
  · intro x s hs
    simp [hs]
  · intro x
    simp [P.total]
  · intro x s hs
    simpa [hs] using P.positive x (f ⁻¹' s) (hf hs)
  · intro x s hs hd a b
    simp only [MeasurableSet.iUnion hs, ite_true, hs]
    rw [Set.preimage_iUnion]
    exact P.weak_iUnion x (fun i => f ⁻¹' s i) (fun i => hf (hs i))
      (fun i j hij => (hd hij).preimage f) a b
  · intro s hs a b
    simpa [hs] using P.weak_measurable (f ⁻¹' s) (hf hs) a b

@[simp] theorem WeakLocalPOVM.mapOutcome_effect {d : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (P : WeakLocalPOVM d H)
    {f : Signal d → Signal d} (hf : Measurable f) (x : Signal d)
    {s : Set (Signal d)} (hs : MeasurableSet s) :
    (P.mapOutcome f hf).effect x s = P.effect x (f ⁻¹' s) := by
  classical
  simp [mapOutcome, hs]

/-- Changing actions locally preserves the same state and the Born law. -/
noncomputable def NormalTensorPolicy.postprocess {d : ℕ} (p : NormalTensorPolicy d)
    {f g : Signal d → Signal d} (hf : Measurable f) (hg : Measurable g) : NormalTensorPolicy d where
  leftSpace := p.leftSpace
  rightSpace := p.rightSpace
  state := p.state
  alice := p.alice.mapOutcome f hf
  bob := p.bob.mapOutcome g hg
  toNonSignaling := p.toNonSignaling.postprocess f g hf hg
  born_rectangle := by
    intro x y s t hs ht
    have hm : Measurable (fun z : ActionPair d => (f z.1, g z.2)) :=
      (hf.comp measurable_fst).prodMk (hg.comp measurable_snd)
    rw [p.toNonSignaling.postprocess_joint hf hg, Kernel.map_apply _ hm,
      Measure.map_apply hm (hs.prod ht)]
    have he : (fun z : ActionPair d => (f z.1, g z.2)) ⁻¹' (s ×ˢ t) =
        (f ⁻¹' s) ×ˢ (g ⁻¹' t) := by
      ext z
      rfl
    rw [he, p.born_rectangle x y _ _ (hf hs) (hg ht),
      WeakLocalPOVM.mapOutcome_effect p.alice hf x hs,
      WeakLocalPOVM.mapOutcome_effect p.bob hg y ht]

section PureCompression

variable {E F H K : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

noncomputable def compressedPurePolicy {d m n : ℕ} (P : WeakLocalPOVM d H) (Q : WeakLocalPOVM d K)
    (e : E →ₗᵢ[ℂ] H) (f : F →ₗᵢ[ℂ] K)
    (b : OrthonormalBasis (Fin n) ℂ E) (c : OrthonormalBasis (Fin m) ℂ F)
    (ψ : E ⊗[ℂ] F) (hψ : ‖ψ‖ = 1) : FiniteQuantumPolicy d m :=
  (finitePureMeasurements (tensorAmplitude b c ψ) (tensorAmplitude_norm b c hψ)
    (P.compressMatrix e b) (Q.compressMatrix f c)
    (P.compressMatrix_total e b) (Q.compressMatrix_total f c)).toPolicy

/-- The compressed finite policy has the original Born rectangles for the embedded vector. -/
theorem compressedPurePolicy_born_rectangle {d m n : ℕ} (P : WeakLocalPOVM d H)
    (Q : WeakLocalPOVM d K) (e : E →ₗᵢ[ℂ] H) (f : F →ₗᵢ[ℂ] K)
    (b : OrthonormalBasis (Fin n) ℂ E) (c : OrthonormalBasis (Fin m) ℂ F)
    (ψ : E ⊗[ℂ] F) (hψ : ‖ψ‖ = 1) (x y : Signal d) (s t : Set (Signal d))
    (hs : MeasurableSet s) (ht : MeasurableSet t) :
    let v : TensorHilbert H K := (TensorProduct.mapL e.toContinuousLinearMap f.toContinuousLinearMap ψ :
      H ⊗[ℂ] K)
    (compressedPurePolicy P Q e f b c ψ hψ).joint (x, y) (s ×ˢ t) =
      ENNReal.ofReal (⟪v, completedEffect (P.effect x s) (Q.effect y t) v⟫_ℂ).re := by
  dsimp only
  rw [compressedPurePolicy, finitePureMeasurements_born_rectangle _ _ _ _ _ _ _ _ _ _ hs ht,
    P.compressMatrix_eq_toMatrix e b x s, Q.compressMatrix_eq_toMatrix f c y t]
  rw [← tensorExpectation_eq_reduced_trace b c ψ, tensor_compressEffect_inner]
  rw [completedEffect, ContinuousLinearMap.completion_apply_coe, Completion.inner_coe]

end PureCompression

theorem postprocess_boundedStaticActions {d : ℕ} (p : NonSignalingPolicy d)
    {f g : Signal d → Signal d} (hf : Measurable f) (hg : Measurable g) {R : ℝ}
    (hfb : ∀ u, ‖f u‖ ≤ R) (hgb : ∀ v, ‖g v‖ ≤ R) :
    BoundedStaticActions (p.postprocess f g hf hg) R := by
  intro xy
  have hm : Measurable (fun uv : ActionPair d => (f uv.1, g uv.2)) :=
    (hf.comp measurable_fst).prodMk (hg.comp measurable_snd)
  have hs : MeasurableSet {uv : ActionPair d | ‖uv.1‖ ≤ R ∧ ‖uv.2‖ ≤ R} :=
    (measurableSet_le (measurable_norm.comp measurable_fst) measurable_const).inter
      (measurableSet_le (measurable_norm.comp measurable_snd) measurable_const)
  rw [p.postprocess_joint hf hg, Kernel.map_apply _ hm,
    ae_map_iff hm.aemeasurable hs]
  exact ae_of_all _ fun uv => ⟨hfb uv.1, hgb uv.2⟩

theorem finiteActionMoments_of_boundedStaticActions {d : ℕ} (σ : ℝ)
    {p : NonSignalingPolicy d} {R : ℝ} (hb : BoundedStaticActions p R) :
    FiniteActionMoments σ p := by
  have hsa : MeasurableSet {uv : ActionPair d | ‖uv.1‖ ≤ R ∧ ‖uv.2‖ ≤ R} :=
    (measurableSet_le (measurable_norm.comp measurable_fst) measurable_const).inter
      (measurableSet_le (measurable_norm.comp measurable_snd) measurable_const)
  have hs : MeasurableSet {s : Transcript d | ‖s.2.1‖ ≤ R ∧ ‖s.2.2‖ ≤ R} :=
    measurable_snd hsa
  have hstat : ∀ᵐ s ∂staticLaw σ p, ‖s.2.1‖ ≤ R ∧ ‖s.2.2‖ ≤ R :=
    Measure.ae_compProd_of_ae_ae hs (ae_of_all _ hb)
  have hac : actualLaw σ p ≪ staticLaw σ p :=
    withDensity_absolutelyContinuous _ _
  have hact : ∀ᵐ s : Transcript d ∂actualLaw σ p, ‖s.2.1‖ ≤ R ∧ ‖s.2.2‖ ≤ R :=
    hac.ae_le hstat
  unfold FiniteActionMoments
  have h : (∫⁻ s : Transcript d, ENNReal.ofReal (‖s.2.1‖ ^ 2 + ‖s.2.2‖ ^ 2) ∂actualLaw σ p) ≤
      ∫⁻ _s : Transcript d, ENNReal.ofReal (R^2 + R^2) ∂actualLaw σ p :=
    lintegral_mono_ae (μ := actualLaw σ p)
      (hact.mono (fun (s : Transcript d) h =>
        ENNReal.ofReal_le_ofReal (add_le_add
          (pow_le_pow_left₀ (norm_nonneg _) h.1 2)
          (pow_le_pow_left₀ (norm_nonneg _) h.2 2))))
  exact h.trans_lt (by simp)

noncomputable def boundedNormalTensorValue (d : ℕ) (σ t : ℝ) : ℝ≥0∞ :=
  ⨅ p : {p : NormalTensorPolicy d // ∃ R : ℝ, BoundedStaticActions p.toNonSignaling R},
    policyCost σ t p.1.toNonSignaling

/-- Bounded actions suffice for the normal infimum in the original Gaussian cost. -/
theorem normalTensorValue_eq_bounded (d : ℕ) (σ t : ℝ) :
    normalTensorValue d σ t = boundedNormalTensorValue d σ t := by
  apply le_antisymm
  · apply le_iInf
    intro p
    obtain ⟨R, hR⟩ := p.2
    let q : {q : NormalTensorPolicy d // FiniteActionMoments σ q.toNonSignaling} :=
      ⟨p.1, finiteActionMoments_of_boundedStaticActions σ hR⟩
    exact iInf_le (fun q : {q : NormalTensorPolicy d // FiniteActionMoments σ q.toNonSignaling} =>
      policyCost σ t q.1.toNonSignaling) q
  · apply le_iInf
    intro p
    by_contra! h
    have h' : policyCost σ t p.1.toNonSignaling < boundedNormalTensorValue d σ t := h
    obtain ⟨k, m, hkm⟩ := exists_bounded_postprocess_cost_lt p.2 h'
    let q := p.1.postprocess (measurable_clipAtZero d k) (measurable_clipAtZero d m)
    let R : ℝ := max (k : ℝ) (m : ℝ)
    have hq : BoundedStaticActions q.toNonSignaling R :=
      postprocess_boundedStaticActions p.1.toNonSignaling (measurable_clipAtZero d k)
        (measurable_clipAtZero d m)
        (fun a => (norm_clipAtZero_le (Nat.cast_nonneg k) a).trans (le_max_left _ _))
        (fun a => (norm_clipAtZero_le (Nat.cast_nonneg m) a).trans (le_max_right _ _))
    let r : {q : NormalTensorPolicy d // ∃ R : ℝ, BoundedStaticActions q.toNonSignaling R} :=
      ⟨q, ⟨R, hq⟩⟩
    have hr : boundedNormalTensorValue d σ t ≤ policyCost σ t q.toNonSignaling :=
      iInf_le (fun q : {q : NormalTensorPolicy d // ∃ R : ℝ, BoundedStaticActions q.toNonSignaling R} =>
        policyCost σ t q.1.toNonSignaling) r
    exact (not_lt_of_ge hr) hkm

#print axioms normalTensorValue_eq_bounded
#print axioms WeakLocalPOVM.mapOutcome
#print axioms NormalTensorPolicy.postprocess
#print axioms compressedPurePolicy_born_rectangle
#print axioms finiteActionMoments_of_boundedStaticActions

end Journal.Gaussian
