import FineCaps.Basic
import ActiveBins.Physical
import QuantumOrder.Physical

namespace Journal.FineLoss

open Matrix MeasureTheory Filter Set
open Gaussian Gaussian.Threshold SectorEffort QuantumGeometry ActiveBins
open FineCaps QuantumCaps QuantumScalar QuantumOrder Shorting KernelBound
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator BigOperators Topology

noncomputable section

variable {d n : ℕ} {s ρ σ η ε t ζ κ U : ℝ} {p : FiniteQuantumPolicy d n}
variable {F : FineSectors d s ρ σ η ε t ζ} {m : Type} [Fintype m] [DecidableEq m]

/-- The actual active source row after the common lift and fine-cell compression. -/
def compressedRow (L : LiftedCaps F κ p U m) (i : F.Index) (j : ActiveIndex F κ i) : Mat m :=
  compress (L.P i) (liftState L.J (row F κ p i j))

/-- The cap used for every compressed source row of the cell. -/
def scaledCap (L : LiftedCaps F κ p U m) (i : F.Index) : Mat m :=
  (1 + t ^ κ) • L.τ i

/-- The actual mode window with the direction of the cell's physical representative. -/
def cellWindow (F : FineSectors d s ρ σ η ε t ζ) (εw : ℝ) (i : F.Index) : Set (Signal d) :=
  modeWindow σ εw t (unitDirection (F.center i))

theorem cellWindow_measurable (F : FineSectors d s ρ σ η ε t ζ) (εw : ℝ) (i : F.Index) :
    MeasurableSet (cellWindow F εw i) :=
  Window.crossoverWindow_measurable _ _ _ _

theorem height_smul_direction (F : FineSectors d s ρ σ η ε t ζ) (i : F.Index) :
    ‖F.center i‖ • unitDirection (F.center i) = F.center i := by
  rw [unitDirection, smul_smul, mul_inv_cancel₀ (F.center_norm_pos i).ne', one_smul]

theorem compressedRow_posSemidef (L : LiftedCaps F κ p U m) (ht : 0 < t)
    (hP : 0 < rareMassScale σ t) (i : F.Index) (j : ActiveIndex F κ i) :
    (compressedRow L i j).PosSemidef :=
  compress_posSemidef (L.projection_hermitian i)
    ((row_bounds F κ p ht hP i j).1.mul_mul_conjTranspose_same L.J)

/-- One scalar loss per physical fine cell. Its pointwise comparison works
simultaneously for every Hermitian observable on the enlarged space. -/
structure LossControl (L : LiftedCaps F κ p U m) (εw ω c u : ℝ) where
  loss : F.Index → Signal d → ℝ
  integrable : ∀ i, Integrable (loss i)
  nonneg : ∀ i z, 0 ≤ loss i z
  pointwise : ∀ i z (A : Mat m), A.IsHermitian →
    loss i z ≤ (noiseLikelihood z).toReal * tracePair (scaledCap L i) (A * A) +
      (noiseLikelihood (z - F.center i)).toReal *
        tracePair (weightedRows (prob F κ i) (compressedRow L i))
          ((A - ‖F.center i‖ • 1) * (A - ‖F.center i‖ • 1))
  cell_soft_cost : ∀ i,
    (∑ j, (compressedRow L i j).trace.re * cellEffort σ t (F.center i) (activeSet F κ i j)) -
      (ω * c) * (∫ z in cellWindow F εw i, loss i z) ≤
      (scaledCap L i).trace.re * (u * t * rareMassScale σ t)
  total_soft_cost :
    (∑ i, ∑ j, (compressedRow L i j).trace.re * cellEffort σ t (F.center i) (activeSet F κ i j)) -
      (ω * c) * (∑ i, ∫ z in cellWindow F εw i, loss i z) ≤
      (1 + t ^ κ) * (U * (1 + 23 * t ^ κ)) * (u * t * rareMassScale σ t)

private theorem center_height_close (hR : 0 < observationScale t) (hε : 0 ≤ ε)
    (F : FineSectors d s ρ σ η ε t ζ) (i : F.Index) :
    |‖F.center i‖ / observationScale t - signalRadius σ| ≤ 3 * ε := by
  have h := (F.center_direction i hR hε).2
  rw [dist_radial_point (F.center_norm_pos i)] at h
  have heq : (‖F.center i‖ / observationScale t - signalRadius σ) * observationScale t =
      ‖F.center i‖ - signalRadius σ * observationScale t := by
    rw [sub_mul, div_mul_cancel₀ _ hR.ne']
  rw [← heq, abs_mul, abs_of_pos hR] at h
  exact (mul_le_mul_iff_left₀ hR).mp h

/-- Uniform physical loss control on the actual fine cells and active bins.
The window width is fixed before the retained-shell tolerance is chosen. -/
theorem eventually_lossControl (d : ℕ) {σ εw ω u : ℝ}
    (hσ : 1 / 2 < σ) (hεw : 0 < εw) (hω : 0 < ω) (hω₁ : ω ≤ 1)
    (hu : weightedScalarMaximum σ ω < u) :
    ∃ δ > (0 : ℝ), δ < 1 ∧ ∀ ζ > (0 : ℝ), ∃ ε₀ > (0 : ℝ),
      ∀ ε > (0 : ℝ), ε < ε₀ → ∀ᶠ t in cheapLimit,
        ∀ (s ρ η κ U c : ℝ), |c - 1| ≤ δ → ∀ (n : ℕ) (p : FiniteQuantumPolicy d n)
          (F : FineSectors d s ρ σ η ε t ζ) (m : Type) [Fintype m] [DecidableEq m]
          (L : LiftedCaps F κ p U m), Nonempty (LossControl L εw ω c u) := by
  have hu₀ : 0 ≤ u := ((weightedScalarMaximum_spec hσ hω).1.trans hu).le
  obtain ⟨δ, hδ, hδ₁, hloss⟩ := eventually_lossBound hσ hεw hω hω₁ hu hu₀ d
  refine ⟨δ, hδ, hδ₁, ?_⟩
  intro ζ hζ
  obtain ⟨εb, hεb, hlog⟩ := eventually_activeUnion_log_mass_le d hσ hδ hζ
  refine ⟨min (δ / 3) εb, lt_min (by positivity) hεb, ?_⟩
  intro ε hε hεsmall
  have hheight : 3 * ε ≤ δ := by
    have hb := hεsmall.trans_le (min_le_left (δ / 3) εb)
    linarith only [hb]
  have ht0 : ∀ᶠ t in cheapLimit, 0 < t :=
    eventually_cheapLimit_iff.mpr ⟨1, zero_lt_one, fun _ ht _ => ht⟩
  filter_upwards [hloss, hlog ε hε (hεsmall.trans_le (min_le_right _ _)), ht0,
    observationScale_tendsto.eventually (eventually_gt_atTop (0 : ℝ)),
    RateBridge.rareMassScale_eventually_pos σ] with t hbound hmass ht hR hP
  intro s ρ η κ U c hc n p F m _ _ L
  classical
  have hcoef : 0 ≤ 1 + t ^ κ := add_nonneg zero_le_one (Real.rpow_nonneg ht.le _)
  have hcell (i : F.Index) : ∃ ℓ : Signal d → ℝ,
      IntegrableOn ℓ (cellWindow F εw i) ∧ (∀ z, 0 ≤ ℓ z) ∧
      (∀ z (A : Mat m), A.IsHermitian →
        ℓ z ≤ (noiseLikelihood z).toReal * tracePair (scaledCap L i) (A * A) +
          (noiseLikelihood (z - F.center i)).toReal *
            tracePair (weightedRows (prob F κ i) (compressedRow L i))
              ((A - ‖F.center i‖ • 1) * (A - ‖F.center i‖ • 1))) ∧
      (∑ j, (compressedRow L i j).trace.re * cellEffort σ t (F.center i) (activeSet F κ i j)) -
        (ω * c) * (∫ z in cellWindow F εw i, ℓ z) ≤
        (scaledCap L i).trace.re * (u * t * rareMassScale σ t) := by
    have hi := hbound (ActiveIndex F κ i) m (unitDirection (F.center i)) (activeSet F κ i)
      ‖F.center i‖ c (scaledCap L i) (compressedRow L i) (norm_unitDirection (F.center_norm_pos i))
      (activeSet_measurable F κ i) (activeSet_pairwiseDisjoint F κ i ht)
      ((center_height_close hR hε.le F i).trans hheight) hc (hmass s ρ η κ F i)
      ((L.cap_pos i).smul hcoef) (compressedRow_posSemidef L ht hP i) (L.compressed_le i)
    have hprob : prob F κ i = (fun j : ActiveIndex F κ i =>
        (sourceLaw d σ).real (activeSet F κ i j)) := rfl
    simpa only [lossBound, cellWindow, height_smul_direction, hprob] using hi
  choose ℓ hInt hnonneg hpoint hsoft using hcell
  let loss (i : F.Index) := (cellWindow F εw i).indicator (ℓ i)
  have hwindow (i : F.Index) : (∫ z in cellWindow F εw i, loss i z) =
      ∫ z in cellWindow F εw i, ℓ i z :=
    setIntegral_congr_fun (cellWindow_measurable F εw i) (fun z hz => indicator_of_mem hz _)
  have hsoft' (i : F.Index) :
      (∑ j, (compressedRow L i j).trace.re * cellEffort σ t (F.center i) (activeSet F κ i j)) -
        (ω * c) * (∫ z in cellWindow F εw i, loss i z) ≤
        (scaledCap L i).trace.re * (u * t * rareMassScale σ t) := by
    rw [hwindow]
    exact hsoft i
  refine ⟨⟨loss, fun i => (integrable_indicator_iff (cellWindow_measurable F εw i)).mpr (hInt i),
    ?_, ?_, hsoft', ?_⟩⟩
  · intro i z
    by_cases hz : z ∈ cellWindow F εw i
    · simpa only [loss, indicator_of_mem hz] using hnonneg i z
    · simp only [loss, indicator_of_notMem hz, le_refl]
  · intro i z A hA
    by_cases hz : z ∈ cellWindow F εw i
    · simpa only [loss, indicator_of_mem hz] using hpoint i z A hA
    · rw [show loss i z = 0 from indicator_of_notMem hz _]
      exact (hnonneg i z).trans (hpoint i z A hA)
  · have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hsoft' i)
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul] at hsum
    refine hsum.trans (mul_le_mul_of_nonneg_right ?_ (mul_nonneg (mul_nonneg hu₀ ht.le) hP.le))
    simpa only [scaledCap, Matrix.trace_smul, Complex.smul_re, smul_eq_mul, ← Finset.mul_sum] using
      mul_le_mul_of_nonneg_left L.total_cap_trace_le hcoef

#print axioms compressedRow_posSemidef
#print axioms cellWindow_measurable
#print axioms height_smul_direction
#print axioms LossControl.integrable
#print axioms LossControl.nonneg
#print axioms LossControl.pointwise
#print axioms LossControl.cell_soft_cost
#print axioms LossControl.total_soft_cost
#print axioms eventually_lossControl

end
end Journal.FineLoss
