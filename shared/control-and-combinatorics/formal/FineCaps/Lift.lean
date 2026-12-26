import FineCaps.Basic
import FineTests.Tests

namespace Journal.FineCaps

open Matrix MeasureTheory Set
open Journal.Gaussian Journal.SectorEffort Journal.ActiveBins Journal.QuantumGeometry
open Journal.QuantumCaps Journal.Testing Journal.Shorting Journal.KernelBound
open Journal.FineTests Journal.ExactSteering
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator

noncomputable section

variable {d n : ℕ} {s ρ σ η ε t ζ : ℝ}

private theorem exactBound_nonneg {D U : ℝ} (h : ExactBound.{0,0} d D U) : 0 ≤ U := by
  have h₀ := h (I := Fin 0) (n := Fin 1) (fun _ => 0) 1 (fun _ => 0)
    (fun i => Fin.elim0 i) Matrix.PosSemidef.one (fun i => Fin.elim0 i)
    (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
  simpa [Matrix.trace] using h₀

/-- Apply sector_lift to the active conditional rows of the actual retained
fine sectors. ActiveIndex gives the source probability cutoff. -/
theorem sector_lift (F : FineSectors d s ρ σ η ε t ζ) (κ : ℝ) (p : FiniteQuantumPolicy d n)
    {D U β : ℝ} (hbound : ExactBound.{0,0} d D U)
    (ht : 0 < t) (ht₁ : t < 1) (hMass : 0 < rareMassScale σ t)
    (hκ : 0 < κ) (hrate : 11 * κ ≤ β / 2)
    (hI : (Fintype.card F.Index : ℝ) * t ^ κ ≤ 1)
    (hRowCount : ∀ i, (Fintype.card (ActiveIndex F κ i) : ℝ) * t ^ κ ≤ 1)
    (hsector : SectorTests F p β)
    (hcross : ∀ i j : F.Index, i.1 ≠ j.1 →
      dist (unitDirection (F.center i)) (unitDirection (F.center j)) < D →
      CrossSectorTest F p β i j) :
    ∃ (m : Type) (_ : Fintype m) (_ : DecidableEq m), Nonempty (LiftedCaps F κ p U m) := by
  have hg : 0 < t ^ κ := Real.rpow_pos_of_pos ht κ
  have hg' : t ^ κ ≤ 1 := Real.rpow_le_one ht.le ht₁.le hκ.le
  have hpower : t ^ (β / 2) ≤ (t ^ κ) ^ 11 := by
    rw [← Real.rpow_natCast (t ^ κ) 11, ← Real.rpow_mul ht.le]
    apply Real.rpow_le_rpow_of_exponent_ge ht ht₁.le
    simpa only [Nat.cast_ofNat, mul_comm κ] using hrate
  have htestRate : rareMassScale σ t * t ^ (β / 2) ≤ rareMassScale σ t * (t ^ κ) ^ 11 :=
    mul_le_mul_of_nonneg_left hpower hMass.le
  let sector (i : F.Index) := i.1
  let direction (i : F.Index) := unitDirection (F.center i)
  have hunit (i : F.Index) : ‖direction i‖ = 1 := norm_unitDirection (F.center_norm_pos i)
  have hdis : ∀ i j, i ≠ j → sector i = sector j → Disjoint (F.readout i) (F.readout j) := by
    rintro ⟨i, k⟩ ⟨j, l⟩ hkl hij
    change i = j at hij
    subst j
    exact F.readout_pairwiseDisjoint i (fun he => hkl (by subst l; rfl))
  obtain ⟨y, _, hy⟩ := hsector
  have hrow (i : F.Index) (j : ActiveIndex F κ i) :=
    row_bounds F κ p ht hMass i j
  have hleak (i : F.Index) (j : ActiveIndex F κ i) :
      prob F κ i j * tracePair (row F κ p i j) (1 - p.bob.outcome (y (sector i)) (F.readout i)) ≤
        rareMassScale σ t * (t ^ κ) ^ 11 :=
    (hy i _ (activeSet_measurable F κ i j)).trans htestRate
  have htest : ∀ i j : F.Index, i ≠ j → dist (direction i) (direction j) < D →
      sector i ≠ sector j → ∃ E : QuantumMatrix n, IsEffect E ∧
        (∀ k : ActiveIndex F κ i, prob F κ i k * tracePair (row F κ p i k) (1 - E) ≤
          rareMassScale σ t * (t ^ κ) ^ 11) ∧
        (∀ l : ActiveIndex F κ j, prob F κ j l * tracePair (row F κ p j l) E ≤
          rareMassScale σ t * (t ^ κ) ^ 11) := by
    intro i j _ hd hs
    obtain ⟨y', _, hEffect, herrors⟩ := hcross i j hs hd
    let E := p.bob.outcome y' (readoutBall (F.center i) s (observationScale t))
    refine ⟨E, hEffect, ?_, ?_⟩
    · intro k
      exact (herrors (activeSet F κ i k) ∅ (activeSet_measurable F κ i k)
        MeasurableSet.empty).1.trans htestRate
    · intro l
      exact (herrors ∅ (activeSet F κ j l) MeasurableSet.empty
        (activeSet_measurable F κ j l)).2.trans htestRate
  obtain ⟨m, hm, hmEq, J, P, R, τ, hJ, hPH, hPP, horth, hR, hdom, htr, hmass, hcap, hl⟩ :=
    QuantumCaps.sector_lift hbound (exactBound_nonneg hbound) hg hg' hMass hI hRowCount
      sector direction hunit p.toFiniteQuantumMeasurements y F.readout F.readout_measurable
      hdis (row F κ p) (prob F κ) (fun i j => (hrow i j).1) (fun i j => (hrow i j).2)
      (prob_lower F κ) hleak htest
  let : Fintype m := hm
  let : DecidableEq m := hmEq
  have hdiff (i : F.Index) (j : ActiveIndex F κ i) :
      0 ≤ (row F κ p i j).trace.re - (compress (P i) (liftState J (row F κ p i j))).trace.re := by
    rw [trace_compress_liftState J hJ _ (hPP i), sub_sub_cancel]
    exact tracePair_nonneg ((hrow i j).1.mul_mul_conjTranspose_same J)
      (projection_effect (hPH i) (hPP i)).2
  exact ⟨m, hm, hmEq, ⟨{
    J := J
    P := P
    R := R
    τ := τ
    isometry := hJ
    projection_hermitian := hPH
    projection_idem := hPP
    sector_orthogonal := horth
    reference_pos := hR
    reference_dominates := hdom
    reference_trace_le := htr
    total_cap_trace_le := hmass
    cap_pos := fun i => (hcap i).1
    cap_le := fun i => (hcap i).2.1
    cap_supported := fun i => (hcap i).2.2.1
    compressed_le := fun i => (hcap i).2.2.2
    weighted_leakage_le := hl
    trace_diff_nonneg := hdiff }⟩⟩

#print axioms sector_lift

end
end Journal.FineCaps
