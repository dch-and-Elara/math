import QuantumCaps.Mass

namespace Journal.QuantumCaps
open Matrix Journal.Shorting Journal.KernelBound Journal.Testing Journal.Planar
open Journal.ExactSteering Journal.Gaussian
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section
variable {d : ℕ} {I n S : Type} [Fintype I] [Fintype n] [DecidableEq n]
set_option maxHeartbeats 1200000

omit [DecidableEq n] in
theorem weighted_test {g q : ℝ} (hg : 0 < g) (hq : 0 < q)
    (hI : (Fintype.card I : ℝ)*g ≤ 1) (p : I → ℝ) (B : I → Mat n) (F : Mat n)
    (ht : ∀ i, p i * tracePair (B i) F ≤ q*g^11) :
    tracePair (weightedRows p B) F ≤ q*g^10 := by
  rw [weightedRows, tracePair_sum_left]
  calc
    _ ≤ ∑ _ : I, q*g^11 := Finset.sum_le_sum fun i _ => by rw [tracePair_smul_left]; exact ht i
    _ = ((Fintype.card I : ℝ)*g) * (q*g^10) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring
    _ ≤ _ := mul_le_of_le_one_left (by positivity) hI

/-- A dimension-independent bound for all conditional rows, including rows of
zero trace. The reference and support constraints are kept for allocating
the true receiver cost. -/
theorem sector_caps {D U g q : ℝ} (hbound : ExactBound.{0,0} d D U) (hU : 0 ≤ U)
    (hg : 0 < g) (hg' : g ≤ 1) (hq : 0 < q) (hI : (Fintype.card I : ℝ)*g ≤ 1)
    {J : I → Type} [∀ i, Fintype (J i)] (hJ : ∀ i, (Fintype.card (J i) : ℝ)*g ≤ 1)
    (sector : I → S) (e : I → Signal d) (he : ∀ i, ‖e i‖ = 1)
    (ρ : Mat n) (P : I → Mat n) (B : ∀ i, J i → Mat n) (p : ∀ i, J i → ℝ)
    (hρ : ρ.PosSemidef) (htr : ρ.trace.re = 1)
    (hP : ∀ i, (P i).IsHermitian) (hPP : ∀ i, P i * P i = P i)
    (horth : ∀ i j, i ≠ j → sector i = sector j → P i * P j = 0)
    (hB : ∀ i j, (B i j).PosSemidef) (hdom : ∀ i j, B i j ≼ ρ) (hp : ∀ i j, q*g ≤ p i j)
    (hleak : ∀ i j, p i j * tracePair (B i j) (1-P i) ≤ q*g^11)
    (htest : ∀ i j, i ≠ j → dist (e i) (e j) < D → sector i ≠ sector j →
      ∃ F : Mat n, IsEffect F ∧
        (∀ k, p i k * tracePair (B i k) (1-F) ≤ q*g^11) ∧
        (∀ k, p j k * tracePair (B j k) F ≤ q*g^11)) :
    ∃ (R : Mat n) (τ : I → Mat n), R.PosSemidef ∧ ρ ≼ R ∧ R.trace.re ≤ 1+3*g ∧
      (∑ i, (τ i).trace.re) ≤ U*(1+23*g) ∧
      (∀ i, (τ i).PosSemidef ∧ τ i ≼ R ∧
        SupportedOn (τ i) (LinearMap.range (P i).toEuclideanLin) ∧
        ∀ j, compress (P i) (B i j) ≼ (1+g) • τ i) := by
  obtain ⟨R,hR,heq,hρR,_,τ,hτ⟩ :=
    common_projected_caps ρ hρ P B p hg (mul_pos hq hg) hP hB hdom hp
  let A i := weightedRows (p i) (B i)
  have hA i : (A i).PosSemidef :=
    weightedRows_posSemidef _ _ (fun j => (mul_pos hq hg).le.trans (hp i j)) (hB i)
  have hl i : tracePair (A i) (1-P i) ≤ q*g^10 :=
    weighted_test hg hq (hJ i) (p i) (B i) _ (hleak i)
  have hr : R.trace.re ≤ 1+3*g := by
    rw [heq]
    refine (commonReference_trace_budget ρ (fun k : Sigma J => P k.1)
      (fun k => B k.1 k.2) (fun k => p k.1 k.2) hg (mul_pos hq hg)
      (fun k => hp k.1 k.2) (fun k => hB k.1 k.2) (fun k => hP k.1)
      (fun k => hPP k.1)).trans ?_
    rw [htr]
    apply reference_arithmetic hg hg' hq hI
    rw [Fintype.sum_sigma,← Finset.card_univ,← nsmul_eq_mul,← Finset.sum_const]
    refine Finset.sum_le_sum fun i _ => ?_
    simpa only [A,weightedRows,tracePair_sum_left,tracePair_smul_left] using hl i
  have hd i : τ i ≼ R := loewner_trans (hτ i).2.2.1 (shorted_le _ _ _)
  refine ⟨R,τ,hR,hρR,hr,?_,fun i => ⟨(hτ i).1,hd i,(hτ i).2.1,(hτ i).2.2.2.2⟩⟩
  refine sector_mass hbound hU hg hg' hq hI sector e he R P A τ hR hr hP hPP horth hA
    (fun i => (hτ i).1) (fun i => (hτ i).2.1) hd ?_ hl ?_
  · intro i
    have h := (hτ i).2.2.2.1
    rw [compress_weightedRows] at h
    exact h
  · intro i j hij he' hs
    obtain ⟨F,hF,hi,hj⟩ := htest i j hij he' hs
    exact ⟨F,hF,weighted_test hg hq (hJ i) (p i) (B i) _ hi,
      weighted_test hg hq (hJ j) (p j) (B j) _ hj⟩

#print axioms sector_caps
end
end Journal.QuantumCaps
