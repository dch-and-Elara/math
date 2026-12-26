import LiftReadout.Budget
import QuantumCost.Arithmetic
import TotalEffort.Physical
import CapsReady.Lift

namespace Journal.QuantumCost
open Journal.Annulus Journal.SectorGrid Journal.Coarse Journal.Comparison
open Journal.Gaussian Journal.Gaussian.Threshold Journal.SectorEffort Journal.Profitable
open Journal.FineCaps Journal.FineLoss Journal.LiftReadout Journal.ActiveBins Journal.FineWindows
open Journal.CapsReady Journal.ExactSteering Journal.QuantumWindows Journal.RateBridge
open MeasureTheory Filter
open scoped ComplexOrder MatrixOrder Topology ENNReal
noncomputable section
variable {d n : ℕ} {s ρ σ η ε t ζ κ U e ω a u b ξ γ : ℝ}
  {F : FineSectors d s ρ σ η ε t ζ} {p : FiniteQuantumPolicy d n}
set_option maxHeartbeats 1000000
set_option maxRecDepth 8000

/-- The finite-window estimate, with all quantities measured in the original
Gaussian law. This is independent of the spectral comparison. -/
def PaidReadout (F : FineSectors d s ρ σ η ε t ζ) (p : FiniteQuantumPolicy d n)
    (κ B ξ e : ℝ) : Prop :=
  (∀ i, IntegrableOn (rawRare F p κ B i) (cellWindow F e i)) ∧
  (∀ i z, 0 ≤ rawRare F p κ B i z) ∧
  Window.likelihoodFactor (2*observationScale t) (SignalGrid.gridConstant d * t^ζ) *
    (∑ i, ∫ z in cellWindow F e i, rawRare F p κ B i z) ≤
      (∑ i, ∫ q in F.event i, ‖q.2.1-q.2.2‖^2 ∂actualLaw σ p.toNonSignaling) +
      4 * B * (SignalGrid.gridConstant d*t^ζ) * discardedProbability σ t p.toNonSignaling * t^(1-ξ)

def ReadoutEstimate : Prop :=
  ∀ {d n : ℕ} {s ρ σ η ε t ζ κ B b ξ e : ℝ}
    (F : FineSectors d s ρ σ η ε t ζ) (p : FiniteQuantumPolicy d n),
    0 < t → t < 1 → FiniteActionMoments σ p.toNonSignaling →
    0 ≤ B → (∀ i, ‖F.center i‖ ≤ B) → FineWindowBounds F b ξ e →
    PaidReadout F p κ B ξ e

theorem height_bound (hW : FineWindowBounds F b ξ e) (hR : 0 < observationScale t)
    (he : ε < 1/8) (i : F.Index) : ‖F.center i‖ ≤ (signalRadius σ + 2) * observationScale t := by
  apply (div_le_iff₀ hR).mp
  have hh := (abs_le.mp (hW.height_ratio_error_le i)).2
  unfold FineWindows.height at hh
  linarith only [hh,he]

theorem weighted_cost_at_scale {m : Type} [Fintype m] [DecidableEq m]
    {L : LiftedCaps F κ p U m} {B δ δ₀ : ℝ}
    (Q : LossControl L e ω (1-a) u)
    (hp : NearGain σ γ t p.toNonSignaling) (ht : 0 < t) (hP : 0 < rareMassScale σ t)
    (hω : 0 < ω) (hω' : ω ≤ 1) (ha : 0 < a) (ha' : a ≤ 1)
    (hd : 0 ≤ δ₀) (hda : δ₀ ≤ a) (hg : t^κ ≤ a/2)
    (hf : 1-a/2 ≤ Window.likelihoodFactor (2*observationScale t) (SignalGrid.gridConstant d*t^ζ))
    (hB : 0 ≤ B) (hh : ∀ i, ‖F.center i‖ ≤ B)
    (hj : ∀ i, (Fintype.card (ActiveIndex F κ i) : ℝ)*t^κ ≤ 1)
    (hW : FineWindowBounds F b ξ e) (hr : PaidReadout F p κ B ξ e)
    (hbase : ω * ((affineValue d σ t).toReal - (policyCost σ t p.toNonSignaling).toReal +
      (1-min (δ₀/2) (1/2)) * (centralReceiverSquare p.toNonSignaling (FineWindows.union F e)).toReal +
      (∑ i, ∫ q in F.event i, ‖q.2.1-q.2.2‖^2 ∂actualLaw σ p.toNonSignaling)) ≤
        t * (∑ i, effortOn σ p.toNonSignaling (F.event i)) + δ₀*(t*rareMassScale σ t))
    (heff : t * (∑ i, effortOn σ p.toNonSignaling (F.event i)) ≤
      (∑ i, ∑ j, (compressedRow L i j).trace.re *
        QuantumOrder.cellEffort σ t (F.center i) (activeSet F κ i j)) + δ₀*t*rareMassScale σ t)
    (hx : LiftReadout.centralError d B (t^κ) * (t * rareMassScale σ t * t^(-ξ)) ≤ δ₀*(t*rareMassScale σ t))
    (hy : (Fintype.card F.Index : ℝ) * (t^(1-ξ) * disturbance (rareMassScale σ t) B (t^κ)) ≤
      δ₀*(t*rareMassScale σ t))
    (hz : 4*B*(SignalGrid.gridConstant d*t^ζ)*discardedProbability σ t p.toNonSignaling*t^(1-ξ) ≤
      δ₀*(t*rareMassScale σ t))
    (hc : (1+t^κ)*(U*(1+23*t^κ))*u + 5*δ₀ ≤ U*u + δ) :
    ω * ((affineValue d σ t).toReal - (policyCost σ t p.toNonSignaling).toReal) ≤
      (U*u + δ) * (t*rareMassScale σ t) := by
  rw [mul_assoc δ₀] at heff
  have hbudget := cost_budget Q hB ht hP hp hh hj hW hr.1
  have hsoft := Q.total_soft_cost
  rw [mul_assoc u t] at hsoft
  exact settle hω hω' ha ha' hd hda (Real.rpow_nonneg ht.le κ) hg hf (mul_pos ht hP).le
    ENNReal.toReal_nonneg (Finset.sum_nonneg fun i _ => integral_nonneg (hr.2.1 i))
    hbase heff hsoft hbudget hr.2.2 hx hy hz hc

#print axioms weighted_cost_at_scale
end
end Journal.QuantumCost
