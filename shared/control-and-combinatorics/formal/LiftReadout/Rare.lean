import LiftReadout.Central

namespace Journal.LiftReadout
open Matrix Journal.Shorting Journal.KernelBound Journal.Testing Journal.Gaussian Journal.QuantumCaps
open Journal.QuantumGeometry Journal.CentralReadout Journal.FineCaps Journal.SectorEffort Journal.ActiveBins
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator RealInnerProductSpace
noncomputable section
variable {m : Type} [Fintype m] [DecidableEq m] {d n : ℕ}
variable {s ρ σ η ε t ζ κ U : ℝ} {F : FineSectors d s ρ σ η ε t ζ}
  {p : FiniteQuantumPolicy d n}
set_option maxHeartbeats 700000
set_option maxRecDepth 4096

def rawRare (F : FineSectors d s ρ σ η ε t ζ) (p : FiniteQuantumPolicy d n)
    (κ B : ℝ) (i : F.Index) (z : Signal d) : ℝ :=
  ∑ j, (noiseLikelihood (z - F.center i)).toReal * (prob F κ i j *
    tracePair (row F κ p i j) (operatorMoment (p.bob.outcome z)
      (fun v => (along B (unitDirection (F.center i)) v - ‖F.center i‖)^2)))

def disturbance (P B g : ℝ) : ℝ := (1+g⁻¹)*((2*B)^2*(P*g^10))

theorem rare_average (L : LiftedCaps F κ p U m) {B : ℝ} (hB : 0 ≤ B)
    (ht : 0 < t) (hP : 0 < rareMassScale σ t) (i : F.Index)
    (hc : ‖F.center i‖ ≤ B) (hj : (Fintype.card (ActiveIndex F κ i) : ℝ)*t^κ ≤ 1)
    (z : Signal d) :
    let Z := localDecoder L B z i
    let Bs j := compress (L.P i) (liftState L.J (row F κ p i j))
    (noiseLikelihood (z-F.center i)).toReal *
      tracePair (weightedRows (prob F κ i) Bs) (squareError Z ‖F.center i‖) ≤
      (1+t^κ) * rawRare F p κ B i z +
      (noiseLikelihood (z-F.center i)).toReal * disturbance (rareMassScale σ t) B (t^κ) := by
  let Z := localDecoder L B z i
  let H := ‖F.center i‖
  let g := t^κ
  let e := unitDirection (F.center i)
  let A j := liftState L.J (row F κ p i j)
  let Y := operatorMoment (p.bob.outcome z) (fun v => (along B e v - H)^2)
  let x := (noiseLikelihood (z-F.center i)).toReal
  let r j := prob F κ i j
  let a j := tracePair (compress (L.P i) (A j)) (squareError Z H)
  let b j := tracePair (row F κ p i j) Y
  let l j := tracePair (A j) (1-L.P i)
  have hg : 0 < g := Real.rpow_pos_of_pos ht κ
  have hr j : 0 ≤ r j := (mul_pos hP hg).le.trans (prob_lower F κ i j)
  have hrow j : r j * a j ≤ (1+g) * (r j * b j) + (1+g⁻¹)*( (B+|H|)^2 * (r j*l j)) := by
    have h := rare_row p.toFiniteQuantumMeasurements z L.isometry (L.projection_hermitian i)
      (L.projection_idem i) (row_bounds F κ p ht hP i j).1 (norm_unitDirection (F.center_norm_pos i))
        hB (H := H) hg
    change a j ≤ (1+g)*b j + (1+g⁻¹)*((B+|H|)^2*l j) at h
    exact (mul_le_mul_of_nonneg_left h (hr j)).trans_eq (by ring)
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hrow j)
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,← Finset.mul_sum] at hsum
  have hl : ∑ j, r j * l j ≤ rareMassScale σ t * g^10 := by
    have h := weighted_test hg hP hj (prob F κ i) A (1-L.P i) (L.weighted_leakage_le i)
    simp only [weightedRows,tracePair_sum_left,tracePair_smul_left] at h
    exact h
  have hl' : (B+|H|)^2 * (∑ j, r j*l j) ≤ (2*B)^2 * (rareMassScale σ t * g^10) := by
    refine (mul_le_mul_of_nonneg_left hl (sq_nonneg _)).trans ?_
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply pow_le_pow_left₀ (by positivity)
    rw [abs_of_nonneg (show 0 ≤ H from norm_nonneg _)]
    unfold H
    linarith only [hc]
  have hall : ∑ j, r j * a j ≤ (1+g) * (∑ j, r j * b j) +
      disturbance (rareMassScale σ t) B g :=
    hsum.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hl' (by positivity)))
  dsimp only
  rw [weightedRows,tracePair_sum_left, rawRare, ← Finset.mul_sum]
  simp only [tracePair_smul_left]
  change x * (∑ j, r j * a j) ≤ (1+g) * (x * ∑ j, r j*b j) + x * _
  exact (mul_le_mul_of_nonneg_left hall (show 0 ≤ x from ENNReal.toReal_nonneg)).trans_eq (by ring)

#print axioms rare_average
end
end Journal.LiftReadout
