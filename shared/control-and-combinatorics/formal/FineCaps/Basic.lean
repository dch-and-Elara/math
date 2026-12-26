import ActiveBins.Basic
import QuantumCaps.Dilation

namespace Journal.FineCaps

open Matrix MeasureTheory
open Journal.Gaussian Journal.SectorEffort Journal.ActiveBins
open Journal.QuantumCaps Journal.Testing Journal.Shorting Journal.KernelBound
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator

noncomputable section

variable {d n : ℕ} {s ρ σ η ε t ζ : ℝ}

/-- The retained conditional row on the full source bin of an active index. -/
def row (F : FineSectors d s ρ σ η ε t ζ) (κ : ℝ) (p : FiniteQuantumPolicy d n)
    (i : F.Index) (j : ActiveIndex F κ i) : QuantumMatrix n :=
  retainedConditionalBin p.toFiniteQuantumMeasurements (sourceLaw d σ) (F.mark i)
    (activeSet F κ i j)

/-- The full source probability used in the row normalization. -/
def prob (F : FineSectors d s ρ σ η ε t ζ) (κ : ℝ) (i : F.Index) (j : ActiveIndex F κ i) : ℝ :=
  (sourceLaw d σ).real (activeSet F κ i j)

theorem prob_lower (F : FineSectors d s ρ σ η ε t ζ) (κ : ℝ)
    (i : F.Index) (j : ActiveIndex F κ i) :
    rareMassScale σ t * t ^ κ ≤ prob F κ i j :=
  activeSet_mass_ge F κ i j

theorem row_bounds (F : FineSectors d s ρ σ η ε t ζ) (κ : ℝ) (p : FiniteQuantumPolicy d n)
    (ht : 0 < t) (hMass : 0 < rareMassScale σ t) (i : F.Index) (j : ActiveIndex F κ i) :
    (row F κ p i j).PosSemidef ∧ row F κ p i j ≼ p.rho :=
  retainedConditionalBin_bounds p.toFiniteQuantumMeasurements (sourceLaw d σ)
    (F.mark_measurable i) (activeSet_mass_pos F κ i ht hMass j)

/-- The fine-sector lift with g = t^κ and q = rareMassScale σ t. The fields
retain the cap constraints and the real-trace information used downstream. -/
structure LiftedCaps (F : FineSectors d s ρ σ η ε t ζ) (κ : ℝ) (p : FiniteQuantumPolicy d n)
    (U : ℝ) (m : Type) [Fintype m] [DecidableEq m] where
  J : Matrix m (Fin n) ℂ
  P : F.Index → Mat m
  R : Mat m
  τ : F.Index → Mat m
  isometry : Jᴴ * J = 1
  projection_hermitian : ∀ i, (P i).IsHermitian
  projection_idem : ∀ i, P i * P i = P i
  sector_orthogonal : ∀ i j, i ≠ j → i.1 = j.1 → P i * P j = 0
  reference_pos : R.PosSemidef
  reference_dominates : liftState J p.rho ≼ R
  reference_trace_le : R.trace.re ≤ 1 + 3 * t ^ κ
  total_cap_trace_le : (∑ i, (τ i).trace.re) ≤ U * (1 + 23 * t ^ κ)
  cap_pos : ∀ i, (τ i).PosSemidef
  cap_le : ∀ i, τ i ≼ R
  cap_supported : ∀ i, SupportedOn (τ i) (LinearMap.range (P i).toEuclideanLin)
  compressed_le : ∀ i j, compress (P i) (liftState J (row F κ p i j)) ≼ (1 + t ^ κ) • τ i
  weighted_leakage_le : ∀ i j,
    prob F κ i j * tracePair (liftState J (row F κ p i j)) (1 - P i) ≤
      rareMassScale σ t * (t ^ κ) ^ 11
  trace_diff_nonneg : ∀ i j,
    0 ≤ (row F κ p i j).trace.re - (compress (P i) (liftState J (row F κ p i j))).trace.re

namespace LiftedCaps

variable {F : FineSectors d s ρ σ η ε t ζ} {κ U : ℝ} {p : FiniteQuantumPolicy d n}
  {m : Type} [Fintype m] [DecidableEq m]

theorem trace_diff_eq_leakage (L : LiftedCaps F κ p U m)
    (i : F.Index) (j : ActiveIndex F κ i) :
    (row F κ p i j).trace.re - (compress (L.P i) (liftState L.J (row F κ p i j))).trace.re =
      tracePair (liftState L.J (row F κ p i j)) (1 - L.P i) := by
  rw [trace_compress_liftState L.J L.isometry _ (L.projection_idem i), sub_sub_cancel]

theorem weighted_trace_diff_le (L : LiftedCaps F κ p U m)
    (i : F.Index) (j : ActiveIndex F κ i) :
    prob F κ i j *
      ((row F κ p i j).trace.re - (compress (L.P i) (liftState L.J (row F κ p i j))).trace.re) ≤
      rareMassScale σ t * (t ^ κ) ^ 11 := by
  rw [L.trace_diff_eq_leakage]
  exact L.weighted_leakage_le i j

end LiftedCaps

#print axioms prob_lower
#print axioms row_bounds
#print axioms LiftedCaps.weighted_trace_diff_le

end
end Journal.FineCaps
