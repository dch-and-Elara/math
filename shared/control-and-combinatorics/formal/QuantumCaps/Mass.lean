import QuantumCaps.Arithmetic
import ExactSteering.Basic

namespace Journal.QuantumCaps
open Matrix Journal.Shorting Journal.KernelBound Journal.Testing Journal.Planar
open Journal.ExactSteering Journal.Gaussian
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section
variable {d : ℕ} {I n S : Type} [Fintype I] [Fintype n] [DecidableEq n]
set_option maxHeartbeats 700000

/-- Midpoint tests and within-sector projections suffice for a uniform
steering bound. The same repair is valid in the plane and in higher dimensions. -/
theorem sector_mass {D U g q : ℝ} (hbound : ExactBound.{0,0} d D U) (hU : 0 ≤ U)
    (hg : 0 < g) (hg' : g ≤ 1) (hq : 0 < q) (hI : (Fintype.card I : ℝ)*g ≤ 1)
    (sector : I → S) (e : I → Signal d) (he : ∀ i, ‖e i‖ = 1)
    (R : Mat n) (P A τ : I → Mat n) (hR : R.PosSemidef) (htr : R.trace.re ≤ 1+3*g)
    (hP : ∀ i, (P i).IsHermitian) (hPP : ∀ i, P i * P i = P i)
    (horth : ∀ i j, i ≠ j → sector i = sector j → P i * P j = 0)
    (hA : ∀ i, (A i).PosSemidef) (hτ : ∀ i, (τ i).PosSemidef)
    (hsupp : ∀ i, SupportedOn (τ i) (LinearMap.range (P i).toEuclideanLin))
    (hdom : ∀ i, τ i ≼ R)
    (hcap : ∀ i, τ i ≼ (g * (q*g))⁻¹ • compress (P i) (A i))
    (hleak : ∀ i, tracePair (A i) (1-P i) ≤ q*g^10)
    (htest : ∀ i j, i ≠ j → dist (e i) (e j) < D → sector i ≠ sector j →
      ∃ F : Mat n, IsEffect F ∧ tracePair (A i) (1-F) ≤ q*g^10 ∧ tracePair (A j) F ≤ q*g^10) :
    (∑ i, (τ i).trace.re) ≤ U*(1+23*g) := by
  classical
  let conflict (i j : I) := dist (e i) (e j) < D
  have hs (i j : I) : conflict i j ↔ conflict j i := by unfold conflict; rw [dist_comm]
  have htr' (i : I) : (τ i).trace.re ≤ 4 := by
    have h := tracePair_mono_left (hdom i) (Matrix.PosSemidef.one (n := n))
    simp only [tracePair, mul_one] at h
    linarith only [h,htr,hg']
  have ht (i j : I) (h : i ≠ j) (h' : conflict i j) (h'' : sector i ≠ sector j) :
      ∃ F : Mat n, IsEffect F ∧ tracePair (τ i) (1-F) + tracePair (τ j) F ≤ 8*g^8 := by
    obtain ⟨F,hF,h₁,h₂⟩ := htest i j h h' h''
    refine ⟨F,hF,?_⟩
    have ha := cap_error (hP i) (hPP i) (hA i) (effect_complement hF) hg hq
      (hcap i) h₁ (hleak i)
    have hb := cap_error (hP j) (hPP j) (hA j) hF hg hq (hcap j) h₂ (hleak j)
    linarith only [ha,hb]
  have herr := repairError_le_sector_tests sector conflict hs τ P (by norm_num : (0:ℝ) ≤ 4)
    (by positivity : 0 ≤ 8*g^8) (pow_pos hg 2) hτ htr' hP hPP hsupp horth ht
  obtain ⟨R',τ',hR',ht',horth',htr''⟩ :=
    finite_matrix_repair conflict hs R τ hR hτ (fun i => Matrix.le_iff.mpr (hdom i)) hg
  have hmass := hbound e R' τ' he hR' (fun i => (ht' i).1)
    (fun i => (ht' i).2.1) horth'
  rw [htr''] at hmass
  refine (Finset.sum_le_sum (fun i _ => (ht' i).2.2)).trans (hmass.trans ?_)
  exact mul_le_mul_of_nonneg_left (repair_arithmetic hg hg' (by positivity) hI htr herr) hU

#print axioms sector_mass
end
end Journal.QuantumCaps
