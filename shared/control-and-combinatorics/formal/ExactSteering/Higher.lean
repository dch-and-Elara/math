import ExactSteering.Geometry
import Gaussian.PhysicalLower
import Mathlib.Data.Fin.Tuple.Basic

namespace Journal.ExactSteering

universe u v

set_option maxHeartbeats 800000

open Journal.Gaussian Journal.KernelBound MeasureTheory Matrix
open scoped BigOperators MatrixOrder Matrix.Norms.L2Operator ComplexOrder

private theorem sqrt_mul_sqrt_eq_zero {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) (hz : A * B = 0) :
    CFC.sqrt A * CFC.sqrt B = 0 := by
  have hAh := (CFC.sqrt_nonneg A).posSemidef.isHermitian
  have hBh := (CFC.sqrt_nonneg B).posSemidef.isHermitian
  have hleft : CFC.sqrt A * B = 0 := by
    apply (Matrix.conjTranspose_mul_self_mul_eq_zero (CFC.sqrt A) B).mp
    rw [hAh.eq, CFC.sqrt_mul_sqrt_self A hA.nonneg, hz]
  apply (Matrix.mul_self_mul_conjTranspose_eq_zero (CFC.sqrt B) (CFC.sqrt A)).mp
  rw [hBh.eq, CFC.sqrt_mul_sqrt_self B hB.nonneg, hleft]

/-- Realize exact cap-kernel steering at its chord cutoff. The finite kernel
bound works before division by the reference trace. -/
theorem strictCap_exactBound {k : ℕ} {θ₀ : ℝ}
    (p : Journal.Lenses.General.StrictCapData k θ₀) (hθπ : p.θ ≤ Real.pi / 2) :
    ExactBound.{u, v} (k + 3) (2 * Real.sin p.θ) (capRatio p) := by
  classical
  intro I n _ _ _ e ρ τ he hρ hτ hdom horth
  let dirs (i : I) : Journal.Lenses.General.Sphere k :=
    ⟨e i, by simpa only [Metric.mem_sphere, dist_zero_right] using he i⟩
  let C := fun i : I => sphericalCap (dirs i) (p.θ + p.ε)
  let μ := Journal.Lenses.General.sphereProb k
  let L := overlapKernel μ C
  let conflict := fun i j : I => angularConflict p.θ (dirs i) (dirs j)
  have hcenter : (Matrix.of fun i j => L i j - p.F ^ 2).PosSemidef :=
    overlapKernel_centered_posSemidef μ C (fun _ => measurableSet_sphericalCap _ _)
      (fun i => p.area (dirs i))
  have hdiag (i) : L i i = p.F := (overlapKernel_diag μ C i).trans (p.area (dirs i))
  have hcap (i j) : L i j ≤ p.F := (overlapKernel_le μ C i j).trans_eq (p.area (dirs i))
  have hsep (i j) (_ : i ≠ j) (h : ¬ conflict i j) : L i j ≤ p.Δ :=
    p.overlap (dirs i) (dirs j) h
  have hF : 0 ≤ p.F - p.Δ := by
    have hprod := mul_nonneg p.area_mem.1 (sub_nonneg.mpr p.area_mem.2)
    have hF₂ : p.F ^ 2 ≤ p.F := by nlinarith only [hprod]
    exact sub_nonneg.mpr ((sub_pos.mp p.centered_pos).le.trans hF₂)
  have hconf : conflictMass conflict (steeringGram τ) = 0 := by
    unfold conflictMass
    refine Finset.sum_eq_zero (fun i _ => Finset.sum_eq_zero (fun j _ => ?_))
    by_cases hc : i ≠ j ∧ conflict i j
    · rw [ite_eq_left hc]
      have hangle : InnerProductGeometry.angle (e i) (e j) < 2 * p.θ := hc.2
      have hab := horth i j hc.1
        (dist_lt_chord_of_angle_lt (he i) (he j) p.θ_pos hθπ hangle)
      change ((CFC.sqrt (τ i) * CFC.sqrt (τ j)).trace).re = 0
      simp [sqrt_mul_sqrt_eq_zero (hτ i) (hτ j) hab]
    · rw [ite_eq_right hc]
  have h := finite_steering_bound L conflict hcenter hdiag hcap hsep p.centered_pos hF
    ρ τ hρ hτ hdom
  dsimp only at h
  rw [hconf, mul_zero, Real.sqrt_zero, add_zero, mul_comm] at h
  exact h

private def appendZero {d : ℕ} (x : Signal d) : Signal (d + 1) :=
  WithLp.toLp 2 (Fin.snoc x.ofLp 0)

private theorem appendZero_norm {d : ℕ} (x : Signal d) : ‖appendZero x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  simp [appendZero, Fin.sum_univ_castSucc]

private theorem appendZero_sub {d : ℕ} (x y : Signal d) :
    appendZero (x - y) = appendZero x - appendZero y := by
  apply WithLp.ofLp_injective
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [appendZero]

private theorem appendZero_dist {d : ℕ} (x y : Signal d) :
    dist (appendZero x) (appendZero y) = dist x y := by
  rw [dist_eq_norm, ← appendZero_sub, appendZero_norm, dist_eq_norm]

/-- A finite exact steering bound restricts to the coordinate hyperplane. -/
theorem ExactBound.lower_dimension {d : ℕ} {D U : ℝ}
    (h : ExactBound.{u, v} (d + 1) D U) : ExactBound.{u, v} d D U := by
  unfold ExactBound at h ⊢
  intro I n _ _ _ e ρ τ he hρ hτ hd ho
  refine h (I := I) (n := n) (fun i => appendZero (e i)) ρ τ
    (fun i => (appendZero_norm (e i)).trans (he i))
    hρ hτ hd ?_
  intro i j hij hdist
  exact ho i j hij (by simpa only [appendZero_dist] using hdist)

/-- The dimension-matched cap data, for direct use with the physical lower
bound in the same dimension. -/
theorem higher_exactBound_same_dimension (k : ℕ) {σ : ℝ} (hσ : 1 / 2 < σ) :
    ∃ p : Journal.Lenses.General.StrictCapData k (Real.arcsin (1 / signalRadius σ)),
      ∃ D > (0 : ℝ), signalRadius σ * D < 2 ∧ ExactBound.{u, v} (k + 3) D (capRatio p) := by
  have ha : 1 < signalRadius σ := by linarith [signalRadius_gt_two hσ]
  obtain ⟨p⟩ := Journal.Lenses.General.strict_cap_data_for_signal_radius (d := k) ha
  obtain ⟨hD, hmargin⟩ := chord_cutoff ha p.θ_pos p.θ_lt
  have hθπ : p.θ ≤ Real.pi / 2 := p.θ_lt.le.trans (Real.arcsin_le_pi_div_two _)
  exact ⟨p, 2 * Real.sin p.θ, hD, hmargin, strictCap_exactBound.{u, v} p hθπ⟩

/-- Cap data in the requested index k+1 also give an exact bound in physical
dimension k+3, by restriction from one higher dimension. -/
theorem higher_exactBound (k : ℕ) {σ : ℝ} (hσ : 1 / 2 < σ) :
    ∃ p : Journal.Lenses.General.StrictCapData (k + 1) (Real.arcsin (1 / signalRadius σ)),
      ∃ D > (0 : ℝ), signalRadius σ * D < 2 ∧ ExactBound.{u, v} (k + 3) D (capRatio p) := by
  obtain ⟨p, D, hD, hmargin, h⟩ := higher_exactBound_same_dimension.{u, v} (k + 1) hσ
  exact ⟨p, D, hD, hmargin, ExactBound.lower_dimension.{u, v} (d := k + 3) h⟩

#print axioms strictCap_exactBound
#print axioms higher_exactBound_same_dimension
#print axioms higher_exactBound

end Journal.ExactSteering
