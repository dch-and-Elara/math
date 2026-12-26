import LiftReadout.Rare
import FineLoss.Physical
import WindowSum.Integral

namespace Journal.LiftReadout
open Matrix Journal.Shorting Journal.KernelBound Journal.Testing Journal.Gaussian Journal.QuantumCaps
open Journal.QuantumGeometry Journal.CentralReadout Journal.FineCaps Journal.SectorEffort Journal.ActiveBins
open Journal.FineLoss Journal.WindowSum MeasureTheory
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator RealInnerProductSpace ENNReal
noncomputable section
variable {m : Type} [Fintype m] [DecidableEq m] {d n : ℕ}
variable {s ρ σ η ε t ζ κ U e ω c u : ℝ} {F : FineSectors d s ρ σ η ε t ζ}
  {p : FiniteQuantumPolicy d n} {L : LiftedCaps F κ p U m}
set_option maxHeartbeats 850000
set_option maxRecDepth 4096

def centralError (d : ℕ) (B g : ℝ) : ℝ := d * (B^2 * (3*g))

def fullCentral (p : FiniteQuantumPolicy d n) (B g : ℝ) (z : Signal d) : ℝ :=
  (1+g) * ((noiseLikelihood z).toReal * clippedSecondMoment B p.toNonSignaling z +
    (noiseLikelihood z).toReal * centralError d B g)

def fullRare (F : FineSectors d s ρ σ η ε t ζ) (p : FiniteQuantumPolicy d n)
    (κ B : ℝ) (i : F.Index) (z : Signal d) : ℝ :=
  (1+t^κ) * rawRare F p κ B i z +
      (noiseLikelihood (z-F.center i)).toReal * disturbance (rareMassScale σ t) B (t^κ)

/-- At a fixed observation the active windows are all in one sector.
The common reference is charged only once, regardless of their number. -/
theorem observation_cost (Q : LossControl L e ω c u) {B : ℝ} (hB : 0 ≤ B)
    (ht : 0 < t) (hP : 0 < rareMassScale σ t)
    (hc : ∀ i, ‖F.center i‖ ≤ B) (hj : ∀ i, (Fintype.card (ActiveIndex F κ i) : ℝ)*t^κ ≤ 1)
    (z : Signal d) (S : Finset F.Index) (hs : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → i.1 = j.1) :
    ∑ i ∈ S, Q.loss i z ≤ fullCentral p B (t^κ) z + ∑ i ∈ S, fullRare F p κ B i z := by
  let x := (noiseLikelihood z).toReal
  let g := t^κ
  let Z := localDecoder L B z
  let f i := tracePair (L.τ i) (Z i * Z i)
  have ha (i : F.Index) : Q.loss i z ≤ (1+g) * x * f i + fullRare F p κ B i z := by
    refine (Q.pointwise i z (Z i) (localDecoder_hermitian L hB z i)).trans (add_le_add ?_
      (rare_average L hB ht hP i (hc i) (hj i) z))
    rw [scaledCap,tracePair_smul_left]
    change x * ((1+g)*f i) ≤ _
    exact le_of_eq (by ring)
  have hg : 0 < g := Real.rpow_pos_of_pos ht κ
  have hx : 0 ≤ x := ENNReal.toReal_nonneg
  refine (Finset.sum_le_sum (fun i _ => ha i)).trans ?_
  rw [Finset.sum_add_distrib,← Finset.mul_sum]
  refine add_le_add ?_ le_rfl
  have hh := mul_le_mul_of_nonneg_left (active_central L hB z S hs)
    (show 0 ≤ (1+g)*x by positivity)
  refine hh.trans (le_of_eq ?_)
  unfold fullCentral centralError g x
  ring

theorem shifted_integrable (v : Signal d) :
    Integrable (fun z => (noiseLikelihood (z-v)).toReal) := by
  have hi : Integrable (fun z : Signal d => (noiseLikelihood z).toReal) :=
    integrable_toReal_of_lintegral_ne_top (noiseLikelihood_measurable d).aemeasurable
      (by rw [noiseLikelihood_integrates_to_one];exact ENNReal.one_ne_top)
  exact hi.comp_sub_right v

theorem fullCentral_integrable (p : FiniteQuantumPolicy d n) {B : ℝ} (hB : 0 ≤ B) (g : ℝ) :
    Integrable (fullCentral p B g) := by
  have hi : Integrable (fun z : Signal d => (noiseLikelihood z).toReal) := by
    simpa only [sub_zero] using shifted_integrable (0 : Signal d)
  exact ((weightedClippedSecondMoment_integrable hB p.toNonSignaling).add
    (hi.mul_const (centralError d B g))).const_mul _

theorem fullRare_integrableOn {B : ℝ} (i : F.Index)
    (hr : IntegrableOn (rawRare F p κ B i) (cellWindow F e i)) :
    IntegrableOn (fullRare F p κ B i) (cellWindow F e i) :=
  (hr.integrable.const_mul _).add ((shifted_integrable _).restrict.mul_const _)

theorem integrated_cost (Q : LossControl L e ω c u) {B : ℝ} (hB : 0 ≤ B)
    (ht : 0 < t) (hP : 0 < rareMassScale σ t)
    (hc : ∀ i, ‖F.center i‖ ≤ B) (hj : ∀ i, (Fintype.card (ActiveIndex F κ i) : ℝ)*t^κ ≤ 1)
    (hd : ∀ i j : F.Index, i.1 ≠ j.1 → Disjoint (cellWindow F e i) (cellWindow F e j))
    (hr : ∀ i, IntegrableOn (rawRare F p κ B i) (cellWindow F e i)) :
    (∑ i, ∫ z in cellWindow F e i, Q.loss i z) ≤
      (∫ z in ⋃ i, cellWindow F e i, fullCentral p B (t^κ) z) +
        ∑ i, ∫ z in cellWindow F e i, fullRare F p κ B i z := by
  refine sum_window_integrals_le volume (cellWindow F e) Q.loss _ _
    (cellWindow_measurable F e) (fun i => (Q.integrable i).restrict)
    (fun i => fullRare_integrableOn i (hr i)) (fullCentral_integrable p hB _).restrict ?_
  intro z _ S hs
  refine observation_cost Q hB ht hP hc hj z S ?_
  exact fun i hi j hj _ => sector_eq_of_mem_active (cellWindow F e) (fun k => k.1)
    (fun {k l} => hd k l) hs hi hj

#print axioms integrated_cost
end
end Journal.LiftReadout
