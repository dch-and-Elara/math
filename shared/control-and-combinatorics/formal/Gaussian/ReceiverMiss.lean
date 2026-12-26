import Gaussian.WitnessEffort
import Gaussian.Bisector
import Receiver.Candidates

namespace Journal.Receiver
open Journal.Gaussian Gaussian.Threshold Filter MeasureTheory Set
open scoped Topology

set_option maxRecDepth 4096
set_option maxHeartbeats 600000

variable {σ r : ℝ}

noncomputable def plateauCenters (σ z R : ℝ) (i : Label) :=
  height σ R z • signalDirection i

noncomputable def nearestRule (σ z r t : ℝ) : CandidateRule :=
  ⟨nearestCandidates (plateauCenters σ z (observationScale t)) (r * observationScale t),
    nearestCandidates_measurable _ _⟩

def missEvent (σ z r R : ℝ) (i : Label) :=
  {x | i ∉ (nearestOffers (plateauCenters σ z R) (r * R)).labels (plateauCenters σ z R i + x)}

theorem missEvent_measurable (σ z r R : ℝ) (i : Label) : MeasurableSet (missEvent σ z r R i) := by
  let o := nearestOffers (plateauCenters σ z R) (r * R)
  exact (o.measurable_labels.comp
    (show Measurable (fun x => plateauCenters σ z R i + x) by fun_prop))
    (Set.to_countable {s | i ∉ s}).measurableSet

/-- At equality in the distance constraint the logarithmic correction to
the plateau height is retained. The bound includes rejection and absence. -/
theorem missEvent_small (hs : 1/2 < σ) (hc : Cell.SteeringCertificate (signalRadius σ))
    (hr : 1 < r) (z : ℝ) (i : Label) :
    Tendsto (fun R => R^2 * (sourceLaw 4 1).real (missEvent σ z r R i) / tariff R)
      atTop (𝓝 0) := by
  classical
  let bad := fun j : Label => j ≠ i ∧ projector i * projector j ≠ 0
  let S := Finset.univ.filter bad
  let A := fun (j : Label) (R : ℝ) => {x | dist (plateauCenters σ z R i + x) (plateauCenters σ z R j)
      ≤ dist (plateauCenters σ z R i + x) (plateauCenters σ z R i)}
  let B := fun R => ⋃ j ∈ S, A j R
  have hu : Tendsto (fun R => R ^ 2 * (sourceLaw 4 1).real (B R) / tariff R)
      atTop (𝓝 0) := by
    apply finite_miss_union (s := S) A B (Eventually.of_forall fun _ => Set.Subset.rfl)
    intro j hj
    obtain ⟨hne,horth⟩ := (Finset.mem_filter.mp hj).2
    have hd : 2 ≤ dist (signalRadius σ • signalDirection i) (signalRadius σ • signalDirection j) := by
      by_contra! h
      exact horth (projector_close_centres hc hne.symm h)
    exact skipped_pair_limit hs z hd
  have h := (radial_miss_limit 4 hr).add hu
  rw [add_zero] at h
  refine squeeze_zero' ?_ ?_ h
  · filter_upwards with R
    exact div_nonneg (mul_nonneg (sq_nonneg _) measureReal_nonneg) (Real.exp_pos _).le
  filter_upwards with R
  have hsub : missEvent σ z r R i ⊆ {x | r*R ≤ ‖x‖} ∪ B R := by
    intro x hx
    rcases nearestOffers_missed (plateauCenters σ z R) (r * R)
        (y := plateauCenters σ z R i + x) (i := i) hx with hrad | ⟨j,hne,hj,horth⟩
    · exact Or.inl (by simpa only [dist_eq_norm, add_sub_cancel_left,mem_ofPred_eq] using hrad)
    · exact Or.inr (mem_iUnion₂.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hne,horth⟩,hj⟩)
  rw [← add_div,← mul_add]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left ((measureReal_mono hsub (measure_ne_top _ _)).trans
      (measureReal_union_le _ _)) (sq_nonneg _)) (Real.exp_pos _).le

theorem witness_miss_moment (hs : 1/2 < σ) (hc : Cell.SteeringCertificate (signalRadius σ))
    (hr : 1 < r) (z : ℝ) (i : Label) :
    Tendsto (fun R =>
      (∫ x in missEvent σ z r R i, R^2 + ‖x‖ ^ 2 ∂sourceLaw 4 1) / tariff R) atTop (𝓝 0) := by
  have h := missEvent_small hs hc hr z i
  have hz := h.add (negligible_noise_moment _ h)
  rw [add_zero] at hz
  apply hz.congr
  intro R
  rw [integral_add (integrable_const _) (source_square_integrable 4 1).restrict,
    setIntegral_const,smul_eq_mul,add_div,mul_comm (R^2)]

#print axioms missEvent_small
#print axioms witness_miss_moment
end Journal.Receiver

