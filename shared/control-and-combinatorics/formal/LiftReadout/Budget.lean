import LiftReadout.Integral
import FineWindows.Bounds

namespace Journal.LiftReadout
open Journal.Annulus Journal.Gaussian Journal.CentralReadout Journal.FineCaps Journal.SectorEffort Journal.FineLoss
open Journal.FineWindows Journal.ActiveBins MeasureTheory
open scoped ENNReal
noncomputable section
variable {m : Type} [Fintype m] [DecidableEq m] {d n : ℕ}
variable {s ρ σ η ε t ζ κ U e ω c u b ξ γ : ℝ} {F : FineSectors d s ρ σ η ε t ζ}
  {p : FiniteQuantumPolicy d n} {L : LiftedCaps F κ p U m}
set_option maxHeartbeats 650000

theorem central_integral (hp : NearGain σ γ t p.toNonSignaling)
    {B g : ℝ} (hB : 0 ≤ B) (hg : 0 ≤ g) (hW : FineWindowBounds F b ξ e) :
    (∫ z in FineWindows.union F e, fullCentral p B g z) ≤
      (1+g) * ((centralReceiverSquare p.toNonSignaling (FineWindows.union F e)).toReal +
        centralError d B g * (t * rareMassScale σ t * t^(-ξ))) := by
  have hi : Integrable (fun z : Signal d => (noiseLikelihood z).toReal) := by
    simpa only [sub_zero] using shifted_integrable (0 : Signal d)
  have hn : 0 ≤ centralError d B g := by unfold centralError; positivity
  unfold fullCentral
  rw [integral_const_mul, integral_add (weightedClippedSecondMoment_integrable hB p.toNonSignaling).restrict
    (hi.mul_const _).restrict,integral_mul_const,mul_comm _ (centralError d B g)]
  exact mul_le_mul_of_nonneg_left (add_le_add (clipped_window_integral_le_nearGain hB p hp _)
    (mul_le_mul_of_nonneg_left (hW.central_mass_le _ hW.union_measurable Set.Subset.rfl) hn))
    (by positivity)

theorem rare_integral {B : ℝ} (hW : FineWindowBounds F b ξ e) (ht : 0 < t)
    (hP : 0 < rareMassScale σ t)
    (hr : ∀ i, IntegrableOn (rawRare F p κ B i) (cellWindow F e i)) :
    (∑ i, ∫ z in cellWindow F e i, fullRare F p κ B i z) ≤
      (1+t^κ) * (∑ i, ∫ z in cellWindow F e i, rawRare F p κ B i z) +
        (Fintype.card F.Index : ℝ) * (t^(1-ξ) * disturbance (rareMassScale σ t) B (t^κ)) := by
  have hn : 0 ≤ disturbance (rareMassScale σ t) B (t^κ) := by unfold disturbance; positivity
  rw [Finset.mul_sum, ← Finset.card_univ, ← nsmul_eq_mul,← Finset.sum_const,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  unfold fullRare
  rw [integral_add ((hr i).integrable.const_mul _) ((shifted_integrable (F.center i)).mul_const _).restrict,
    integral_const_mul,integral_mul_const]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (hW.shifted_mass_le i _ (hW.window_measurable i) Set.Subset.rfl) hn)

/-- Integrating the loss of every mode introduces only the cost of the
augmented reference and the projection disturbance, on their own windows. -/
theorem cost_budget (Q : LossControl L e ω c u) {B : ℝ} (hB : 0 ≤ B)
    (ht : 0 < t) (hP : 0 < rareMassScale σ t) (hp : NearGain σ γ t p.toNonSignaling)
    (hc : ∀ i, ‖F.center i‖ ≤ B) (hj : ∀ i, (Fintype.card (ActiveIndex F κ i) : ℝ)*t^κ ≤ 1)
    (hW : FineWindowBounds F b ξ e)
    (hr : ∀ i, IntegrableOn (rawRare F p κ B i) (cellWindow F e i)) :
    (∑ i, ∫ z in cellWindow F e i, Q.loss i z) ≤
      (1+t^κ) * ((centralReceiverSquare p.toNonSignaling (FineWindows.union F e)).toReal +
        centralError d B (t^κ) * (t * rareMassScale σ t * t^(-ξ))) +
      ((1+t^κ) * (∑ i, ∫ z in cellWindow F e i, rawRare F p κ B i z) +
        (Fintype.card F.Index : ℝ) * (t^(1-ξ) * disturbance (rareMassScale σ t) B (t^κ))) :=
  (integrated_cost Q hB ht hP hc hj (fun _ _ h => hW.disjoint h) hr).trans
    (add_le_add (central_integral hp hB (Real.rpow_nonneg ht.le κ) hW)
      (rare_integral hW ht hP hr))

#print axioms cost_budget
end
end Journal.LiftReadout
