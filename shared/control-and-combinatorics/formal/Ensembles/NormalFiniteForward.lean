import Ensembles.FiniteRectangleModel
import Ensembles.FiniteActionQuantization
import Ensembles.FiniteOutcomeTests

namespace Journal.Gaussian

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

private theorem exists_pos_physical_error_lt {C L K : ℝ≥0∞}
    (h : C < L) (hK : K ≠ ⊤) : ∃ η : ℝ, 0 < η ∧ C + ENNReal.ofReal η * K < L := by
  let f (r : ℝ) := C + ENNReal.ofReal r * K
  have hm : ContinuousAt (fun x : ℝ≥0∞ => x * K) (ENNReal.ofReal (0 : ℝ)) :=
    ENNReal.continuousAt_mul_const (Or.inl hK)
  have hf : ContinuousAt f 0 :=
    continuousAt_const.add (hm.comp ENNReal.continuous_ofReal.continuousAt)
  have h0 : f 0 < L := by simpa [f] using h
  have hnhds : {r : ℝ | f r < L} ∈ 𝓝 (0 : ℝ) := hf.tendsto (Iio_mem_nhds h0)
  obtain ⟨a, b, ⟨ha, hb⟩, hab⟩ := mem_nhds_iff_exists_Ioo_subset.1 hnhds
  exact ⟨b / 2, by linarith, hab ⟨by linarith, by linarith⟩⟩

private theorem range_preimage_eq_univ {d : ℕ} (f : SimpleFunc (Signal d) (Signal d)) :
    f ⁻¹' (f.range : Set (Signal d)) = univ :=
  eq_univ_of_forall (fun u => SimpleFunc.mem_range_self f u)

private theorem exists_finite_cost_below_after_quantization {d : ℕ} (p : NormalTensorPolicy d)
    (f g : SimpleFunc (Signal d) (Signal d)) {R σ t L : ℝ}
    (hR : 0 ≤ R) (hf : ∀ u, ‖f u‖ ≤ R) (hg : ∀ v, ‖g v‖ ≤ R)
    (hL : policyCost σ t (p.postprocess f.measurable g.measurable).toNonSignaling <
      ENNReal.ofReal L) :
    ∃ (m : ℕ) (q : FiniteQuantumPolicy d m),
      FiniteActionMoments σ q.toNonSignaling ∧ policyCost σ t q.toNonSignaling < ENNReal.ofReal L := by
  classical
  let p' := p.postprocess f.measurable g.measurable
  let S := f.range.product g.range
  let E := ∫⁻ xy, physicalPayoffEnvelope R t xy ∂referenceLaw d σ
  have hE : E ≠ ⊤ := (physicalPayoffEnvelope_integral_lt_top d R σ t).ne
  obtain ⟨η, hη, hgap⟩ := exists_pos_physical_error_lt hL
    (ENNReal.mul_ne_top (ENNReal.natCast_ne_top S.card) hE)
  obtain ⟨m, q, hrect, hfull⟩ := p'.finite_rectangle_approx hη
  have hSp (xy : InputPair d) : ∀ᵐ z ∂p'.toNonSignaling.joint xy, z ∈ (S : Set (ActionPair d)) :=
    postprocess_mem_finite_alphabet p.toNonSignaling f g xy
  have hs : MeasurableSet (f.range : Set (Signal d)) := f.range.finite_toSet.measurableSet
  have ht : MeasurableSet (g.range : Set (Signal d)) := g.range.finite_toSet.measurableSet
  have ha (x : Signal d) : p'.alice.effect x (f.range : Set (Signal d)) = 1 := by
    change (p.alice.mapOutcome f f.measurable).effect x (f.range : Set (Signal d)) = 1
    rw [p.alice.mapOutcome_effect f.measurable x hs, range_preimage_eq_univ, p.alice.total]
  have hb (y : Signal d) : p'.bob.effect y (g.range : Set (Signal d)) = 1 := by
    change (p.bob.mapOutcome g g.measurable).effect y (g.range : Set (Signal d)) = 1
    rw [p.bob.mapOutcome_effect g.measurable y ht, range_preimage_eq_univ, p.bob.total]
  have hSq (xy : InputPair d) : ∀ᵐ z ∂q.toNonSignaling.joint xy, z ∈ (S : Set (ActionPair d)) := by
    obtain ⟨x, y⟩ := xy
    change ∀ᵐ z ∂q.joint (x, y), z ∈ (↑(f.range.product g.range) : Set (ActionPair d))
    have hmem : ∀ᵐ z : ActionPair d ∂q.joint (x, y),
        z ∈ ((f.range : Set (Signal d)) ×ˢ (g.range : Set (Signal d))) :=
      (ae_iff_measure_eq (hs.prod ht).nullMeasurableSet).2
        ((hfull x y _ _ hs ht (ha x) (hb y)).trans (measure_univ).symm)
    exact hmem.mono (fun z hz => Finset.mem_product.mpr hz)
  have hqp : BoundedStaticActions q.toNonSignaling R := by
    intro xy
    filter_upwards [hSq xy] with z hz
    obtain ⟨hu, hv⟩ := Finset.mem_product.1 hz
    obtain ⟨u, hu'⟩ := SimpleFunc.mem_range.1 hu
    obtain ⟨v, hv'⟩ := SimpleFunc.mem_range.1 hv
    exact ⟨hu' ▸ hf u, hv' ▸ hg v⟩
  have hpp : BoundedStaticActions p'.toNonSignaling R :=
    postprocess_boundedStaticActions p.toNonSignaling f.measurable g.measurable hf hg
  have hcost := policyCost_le_of_finite_atom_error (σ := σ) (t := t) S hR hqp hpp hSq hSp
    (fun (x, y) (u, v) _ => by
      rw [← Set.singleton_prod_singleton]
      exact hrect x y {u} {v} (measurableSet_singleton u) (measurableSet_singleton v))
  refine ⟨m, q, finiteActionMoments_of_boundedStaticActions σ hqp, hcost.trans_lt ?_⟩
  simpa only [mul_assoc, mul_comm (S.card : ℝ≥0∞) (ENNReal.ofReal η)] using hgap

/-- Every admissible normal ensemble strategy can be beaten up to any
strictly larger cost threshold by a finite matrix strategy. -/
theorem NormalTensorPolicy.exists_finiteQuantumPolicy_cost_lt {d : ℕ} (p : NormalTensorPolicy d)
    {σ t : ℝ} (ht : 0 ≤ t) (hp : FiniteActionMoments σ p.toNonSignaling) {L : ℝ≥0∞}
    (hL : policyCost σ t p.toNonSignaling < L) :
    ∃ (m : ℕ) (q : FiniteQuantumPolicy d m),
      FiniteActionMoments σ q.toNonSignaling ∧ policyCost σ t q.toNonSignaling < L := by
  obtain ⟨M, hPM, hML⟩ := exists_between hL
  let L' := M.toReal
  have hL' : ENNReal.ofReal L' = M := ENNReal.ofReal_toReal hML.ne_top
  obtain ⟨k, n, hkn⟩ := exists_bounded_postprocess_cost_lt hp hPM
  let p' := p.postprocess (measurable_clipAtZero d k) (measurable_clipAtZero d n)
  let R : ℝ := max (k : ℝ) (n : ℝ)
  have hR : 0 ≤ R := (Nat.cast_nonneg k).trans (le_max_left _ _)
  have hb : BoundedStaticActions p'.toNonSignaling R :=
    postprocess_boundedStaticActions p.toNonSignaling (measurable_clipAtZero d k)
      (measurable_clipAtZero d n)
      (fun u => (norm_clipAtZero_le (Nat.cast_nonneg k) u).trans (le_max_left _ _))
      (fun v => (norm_clipAtZero_le (Nat.cast_nonneg n) v).trans (le_max_right _ _))
  obtain ⟨j, hj⟩ := ((ballQuantizer_policyCost_tendsto ht hR hb).eventually_lt_const hkn).exists
  obtain ⟨m, q, hq, hqL⟩ := exists_finite_cost_below_after_quantization p'
    (ballQuantizer d R hR j) (ballQuantizer d R hR j) hR
    (ballQuantizer_bound d R hR j) (ballQuantizer_bound d R hR j) (hL'.symm ▸ hj)
  exact ⟨m, q, hq, (hL' ▸ hqL).trans hML⟩

/-- Enlarging the finite matrix infimum to the normal ensemble resource
does not lower the Gaussian value. -/
theorem quantumValue_le_normalTensorValue (d : ℕ) (σ t : ℝ) (ht : 0 ≤ t) :
    quantumValue d σ t ≤ normalTensorValue d σ t := by
  apply le_iInf
  intro p
  by_contra! h
  obtain ⟨m, q, hq, hlt⟩ := p.1.exists_finiteQuantumPolicy_cost_lt ht p.2 h
  have hQ : quantumValue d σ t ≤ policyCost σ t q.toNonSignaling :=
    (iInf_le _ m).trans (iInf_le
      (fun s : {s : FiniteQuantumPolicy d m // FiniteActionMoments σ s.toNonSignaling} =>
        policyCost σ t s.1.toNonSignaling) ⟨q, hq⟩)
  exact (not_lt_of_ge hQ) hlt

#print axioms NormalTensorPolicy.exists_finiteQuantumPolicy_cost_lt
#print axioms quantumValue_le_normalTensorValue

end Journal.Gaussian
