import Gaussian.OuterCorrection
import Replacement.Effort

namespace Journal.Gaussian
open Filter MeasureTheory Set Comparison ComparisonBound Coarse Posterior
open scoped Topology InnerProductSpace

variable {d : ℕ}
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

noncomputable def physicalPotential {d : ℕ} (s : Transcript d) : ℝ :=
  zeroGain s.2.1 s.1.1

theorem physicalPotential_integrable (σ : ℝ) (p : NonSignalingPolicy d)
    (hm : FiniteActionMoments σ p) : Integrable physicalPotential (actualLaw σ p) := by
  have hx := actual_memLp_source σ p
  exact (hx.integrable_norm_pow (by decide : 2 ≠ 0)).sub
    (((actual_memLp_outputs σ p hm).1.sub hx).integrable_norm_pow (by decide : 2 ≠ 0))

theorem effort_vs_potential {σ t : ℝ} (ht : 0 < t) (s : Transcript d) :
    -(t * physicalPotential s) ≤ tailEffort t (affineSlope σ t) s := by
  have ha := (affineSlope_spec σ ht.le).1
  rw [physicalPotential,Replacement.zeroGain_eq_inner,tailEffort_exact]
  linarith only [mul_nonneg ht.le (mul_nonneg (mul_nonneg ha.1 (sub_nonneg.mpr ha.2))
    (sq_nonneg ‖s.1.1‖))]

noncomputable def innerRare (d : ℕ) (σ η t : ℝ) :=
  Coarse.discarded d (affineSlope σ t) (observationScale t/4) ∩
    {s : Transcript d | ‖s.1.1‖ < η * observationScale t}

theorem innerRare_measurable (d : ℕ) (σ η t : ℝ) : MeasurableSet (innerRare d σ η t) :=
  (measurableSet_discarded _ _).inter (measurableSet_lt (by fun_prop) measurable_const)

noncomputable def outerRare (d : ℕ) (σ η t : ℝ) :=
  Coarse.discarded d (affineSlope σ t) (observationScale t/4) \ innerRare d σ η t

theorem mem_outerRare {σ η t : ℝ} {s : Transcript d} :
    s ∈ outerRare d σ η t ↔ s ∈ Coarse.discarded d (affineSlope σ t) (observationScale t/4) ∧
      η*observationScale t ≤ ‖s.1.1‖ := by
  simp only [outerRare,innerRare,Set.mem_sdiff,mem_inter_iff,Set.mem_ofPred_eq]
  exact ⟨fun h => ⟨h.1, le_of_not_gt fun he => h.2 ⟨h.1,he⟩⟩,fun h => ⟨h.1,fun hc => h.2.not_gt hc.2⟩⟩

def InnerAbsorbed (σ η t : ℝ) (p : NonSignalingPolicy d) : Prop :=
  let a := affineSlope σ t
  let β := gain (a*σ)
  let h := observationScale t/4
  let I := innerRare d σ η t
  0 ≤ (∫ s in I, tailEffort t a s ∂actualLaw σ p) +
    (∫ s in I, discardedCorrection a β s ∂clippedLaw σ a h p)

/-- Only the benefit from positive potential on G is kept. A is an
exceptional event charged at its actual source second moment. -/
theorem retain_potential {σ t η : ℝ} (ht : 0 < t)
    {p : NonSignalingPolicy d} (hm : FiniteActionMoments σ p)
    {G A : Set (Transcript d)} (hG : MeasurableSet G) (hA : MeasurableSet A)
    (hg : G ⊆ outerRare d σ η t)
    (ha : ∀ s ∈ outerRare d σ η t, 0 < physicalPotential s → s ∉ G → s ∈ A) :
    -(∫ s in outerRare d σ η t, tailEffort t (affineSlope σ t) s ∂actualLaw σ p) ≤
      t * (∫ s in G, physicalPotential s ∂actualLaw σ p) +
      t * (∫ s in A, ‖s.1.1‖^2 ∂actualLaw σ p) := by
  let E := outerRare d σ η t
  let μ := actualLaw σ p
  let f : Transcript d → ℝ := fun s => ‖s.1.1‖^2
  have hE : MeasurableSet E := (measurableSet_discarded _ _).diff (innerRare_measurable d σ η t)
  have hX : Integrable f μ := (actual_memLp_source σ p).integrable_norm_pow (by decide)
  have hp := physicalPotential_integrable σ p hm
  have hi := tailEffort_integrable σ t (affineSlope σ t) p hm
  have h := setIntegral_mono_on hi.neg.restrict
    (((hp.indicator hG).add (hX.indicator hA)).const_mul t).restrict hE (fun s hs => by
      simp only [Pi.add_apply,Pi.neg_apply]
      have hn : 0 ≤ A.indicator f s := indicator_nonneg (fun _ _ => sq_nonneg _) _
      have hb : physicalPotential s ≤ G.indicator physicalPotential s + A.indicator f s := by
        by_cases h : s ∈ G
        · rw [indicator_of_mem h]; exact le_add_of_nonneg_right hn
        rw [indicator_of_notMem h,zero_add]
        by_cases he : 0 < physicalPotential s
        · rw [indicator_of_mem (ha s hs he h)]
          exact sub_le_self _ (sq_nonneg _)
        exact (le_of_not_gt he).trans hn
      linarith only [effort_vs_potential (σ := σ) ht s,mul_le_mul_of_nonneg_left hb ht.le])
  simp only [Pi.neg_apply,Pi.add_apply] at h
  rw [integral_neg,integral_const_mul,
    integral_add (hp.indicator hG).restrict (hX.indicator hA).restrict,
    setIntegral_indicator hG,inter_eq_self_of_subset_right hg,setIntegral_indicator hA,mul_add] at h
  exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (setIntegral_mono_set hX.restrict (ae_of_all _ fun _ => sq_nonneg _)
      (Eventually.of_forall fun _ h => h.2)) ht.le))

#print axioms retain_potential
end Journal.Gaussian
