import Ising.TreeGeometry
import Ising.MeasureLaw

namespace Ising

open Finset MeasureTheory
open scoped BigOperators ENNReal
set_option maxHeartbeats 1400000

noncomputable def edgeAgreement (β : ℝ) : ℝ :=
  Real.exp β / (Real.exp β + Real.exp (-β))

lemma edgeAgreement_nonneg (β : ℝ) : 0 ≤ edgeAgreement β :=
  div_nonneg (Real.exp_nonneg _) (add_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))

lemma edgeAgreement_le_one (β : ℝ) : edgeAgreement β ≤ 1 :=
  (div_le_iff₀ (add_pos (Real.exp_pos _) (Real.exp_pos _))).mpr
    (by linarith only [Real.exp_pos (-β)])

lemma edgeAgreement_bias (β : ℝ) : 2*edgeAgreement β - 1 = Real.tanh β := by
  unfold edgeAgreement
  rw [Real.tanh_eq]
  field_simp
  ring

noncomputable def noiseParameter (b : ℕ) (β : ℝ) : TreeVertex b → ℝ
  | .inl _ => 1/2
  | .inr _ => edgeAgreement β

lemma noiseParameter_nonneg (b : ℕ) (β : ℝ) (v : TreeVertex b) : 0 ≤ noiseParameter b β v := by
  cases v <;> simp [noiseParameter, edgeAgreement_nonneg]

lemma noiseParameter_le_one (b : ℕ) (β : ℝ) (v : TreeVertex b) : noiseParameter b β v ≤ 1 := by
  cases v
  · norm_num [noiseParameter]
  · exact edgeAgreement_le_one _

noncomputable def coinMeasure (p : ℝ) : Measure Bool :=
  ENNReal.ofReal p • Measure.dirac true + ENNReal.ofReal (1-p) • Measure.dirac false

theorem coinMeasure_probability (p : ℝ) (h₀ : 0 ≤ p) (h₁ : p ≤ 1) :
    IsProbabilityMeasure (coinMeasure p) := by
  constructor
  simp only [coinMeasure, add_apply, smul_apply,
    Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add h₀ (sub_nonneg.mpr h₁)]
  norm_num

@[simp] lemma coinMeasure_singleton (p : ℝ) (a : Bool) :
    coinMeasure p {a} = ENNReal.ofReal (if a then p else 1-p) := by
  cases a <;> simp [coinMeasure, Measure.dirac_apply']

noncomputable def treeNoise (b : ℕ) (β : ℝ) : Measure (Config (TreeVertex b)) :=
  Measure.infinitePi (fun v ↦ coinMeasure (noiseParameter b β v))

instance (b : ℕ) (β : ℝ) (v : TreeVertex b) :
    IsProbabilityMeasure (coinMeasure (noiseParameter b β v)) :=
  coinMeasure_probability _ (noiseParameter_nonneg b β v) (noiseParameter_le_one b β v)

instance (b : ℕ) (β : ℝ) : IsProbabilityMeasure (treeNoise b β) := by
  unfold treeNoise
  infer_instance

def childSpin (parent keep : Bool) : Bool := if keep then parent else !parent

/-- The argument is reversed so that recursion deletes one terminal edge. -/
def broadcastPath {b : ℕ} (s : Config (TreeVertex b)) (i : Fin (b+1)) :
    List (Fin b) → Bool
  | [] => childSpin (s (.inl PUnit.unit)) (s (.inr (i, [])))
  | a::l => childSpin (broadcastPath s i l) (s (.inr (i, (a::l).reverse)))

def broadcastSpin {b : ℕ} (s : Config (TreeVertex b)) : Config (TreeVertex b)
  | .inl _ => s (.inl PUnit.unit)
  | .inr (i,l) => broadcastPath s i l.reverse

lemma broadcastPath_measurable {b : ℕ} (i : Fin (b+1)) (l : List (Fin b)) :
    Measurable (fun s : Config (TreeVertex b) ↦ broadcastPath s i l) := by
  have h : Measurable (fun z : Bool × Bool ↦ childSpin z.1 z.2) := measurable_of_finite _
  induction l with
  | nil =>
    have h₁ : Measurable (fun s : Config (TreeVertex b) ↦ s (.inl PUnit.unit)) := measurable_pi_apply _
    have h₂ : Measurable (fun s : Config (TreeVertex b) ↦ s (.inr (i, []))) := measurable_pi_apply _
    exact h.comp (h₁.prodMk h₂)
  | cons a l ih =>
    have he : Measurable (fun s : Config (TreeVertex b) ↦ s (.inr (i, (a::l).reverse))) :=
      measurable_pi_apply _
    exact h.comp (ih.prodMk he)

theorem broadcastSpin_measurable (b : ℕ) :
    Measurable (broadcastSpin : Config (TreeVertex b) → Config (TreeVertex b)) := by
  apply Measurable.of_eval
  intro v
  cases v with
  | inl _ => exact measurable_pi_apply _
  | inr v => exact broadcastPath_measurable v.1 v.2.reverse

noncomputable def freeBroadcastMeasure (b : ℕ) (β : ℝ) : Measure (Config (TreeVertex b)) :=
  (treeNoise b β).map broadcastSpin

instance (b : ℕ) (β : ℝ) : IsProbabilityMeasure (freeBroadcastMeasure b β) :=
  (Measure.isProbabilityMeasure_map_iff (broadcastSpin_measurable b).aemeasurable).2 inferInstance

lemma broadcastPath_congr {b r : ℕ} {s t : Config (TreeVertex b)}
    (h : ∀ v, treeDepth v ≤ r → s v = t v) (i : Fin (b+1)) (l : List (Fin b))
    (hl : l.length+1 ≤ r) : broadcastPath s i l = broadcastPath t i l := by
  induction l with
  | nil =>
    have hroot := h (.inl PUnit.unit) (Nat.zero_le _)
    have hedge := h (.inr (i, [])) hl
    simp only [broadcastPath, hroot, hedge]
  | cons j l ih =>
    have he : treeDepth (Sum.inr (i, (j::l).reverse) : TreeVertex b) ≤ r :=
      by simpa [treeDepth] using hl
    have hlt : l.length+1 ≤ r := by simp at hl; omega
    simp only [broadcastPath, ih hlt, h _ he]

theorem broadcastSpin_congr {b r : ℕ} {s t : Config (TreeVertex b)}
    (h : ∀ v, treeDepth v ≤ r → s v = t v) {x : TreeVertex b} (hx : treeDepth x ≤ r) :
    broadcastSpin s x = broadcastSpin t x := by
  cases x with
  | inl _ => exact h (.inl PUnit.unit) (Nat.zero_le _)
  | inr x =>
    exact broadcastPath_congr h x.1 x.2.reverse (by simpa [treeDepth] using hx)

noncomputable def extendBallNoise (b r : ℕ) (s : Config (RegularBall b r)) : Config (TreeVertex b) :=
  fun v ↦ if h : treeDepth v ≤ r then s ((treeBallEquiv b r).symm ⟨v,h⟩) else false

noncomputable def finiteBroadcast (b r : ℕ) (s : Config (RegularBall b r)) : ZeroState (RegularBall b r) :=
  ⟨fun v ↦ broadcastSpin (extendBallNoise b r s) (treeAddress b r v),
    fun _ h ↦ False.elim (notMem_empty _ h)⟩

theorem restrict_broadcastSpin (b r : ℕ) (s : Config (TreeVertex b)) :
    (fun v ↦ broadcastSpin s (treeAddress b r v)) =
      (finiteBroadcast b r (fun v ↦ s (treeAddress b r v))).val := by
  funext v
  apply broadcastSpin_congr _ (treeAddress_depth_le b r v)
  intro w h
  unfold extendBallNoise
  rw [dite_eq_left h]
  exact (congrArg (fun z : {x : TreeVertex b // treeDepth x ≤ r} ↦ s z.val)
    ((treeBallEquiv b r).apply_symm_apply ⟨w,h⟩)).symm

noncomputable def finiteNoiseMass (b r : ℕ) (β : ℝ) (v : RegularBall b r) (x : Bool) : ℝ :=
  if x then noiseParameter b β (treeAddress b r v) else 1-noiseParameter b β (treeAddress b r v)

noncomputable def finiteNoiseLaw (b r : ℕ) (β : ℝ) : Law (Config (RegularBall b r)) where
  mass s := ∏ v, finiteNoiseMass b r β v (s v)
  nonneg s := prod_nonneg fun v _ ↦ by
    cases s v <;> simp [finiteNoiseMass, noiseParameter_nonneg, noiseParameter_le_one]
  total := by
    rw [← Fintype.prod_sum]
    simp [finiteNoiseMass]

theorem finiteNoiseLaw_of_product (b r : ℕ) (β : ℝ) :
    letI : IsProbabilityMeasure ((treeNoise b β).map (fun s v ↦ s (treeBallEmbedding b r v))) :=
      (Measure.isProbabilityMeasure_map_iff (measurable_coord_restrict
        (treeBallEmbedding b r)).aemeasurable).2 inferInstance
    Law.ofMeasure ((treeNoise b β).map (fun s v ↦ s (treeBallEmbedding b r v))) = finiteNoiseLaw b r β := by
  apply Law.ext_mass
  intro s
  change (((treeNoise b β).map (fun a v ↦ a (treeBallEmbedding b r v))) {s}).toReal =
    ∏ v, finiteNoiseMass b r β v (s v)
  unfold treeNoise
  rw [infinitePi_coords_mass (fun v ↦ coinMeasure (noiseParameter b β v)) (treeBallEmbedding b r)]
  rw [ENNReal.toReal_prod]
  apply prod_congr rfl
  intro v _
  cases s v <;> simp [finiteNoiseMass, treeBallEmbedding, ENNReal.toReal_ofReal,
    noiseParameter_nonneg, sub_nonneg.mpr (noiseParameter_le_one b β _)]

end Ising
