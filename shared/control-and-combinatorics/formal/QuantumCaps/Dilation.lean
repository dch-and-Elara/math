import QuantumCaps.Reference

namespace Journal.QuantumCaps
open Matrix Journal.Shorting Journal.KernelBound Journal.Testing
open Journal.ExactSteering Journal.Gaussian
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section
variable {d n : ℕ} {I S m : Type} [Fintype I] [Fintype m] [DecidableEq m]
set_option maxHeartbeats 1200000

def liftState (V : Matrix m (Fin n) ℂ) (A : QuantumMatrix n) : Mat m := V * A * Vᴴ

omit [DecidableEq m] in
theorem trace_liftState (V : Matrix m (Fin n) ℂ) (hV : Vᴴ * V = 1) (A : QuantumMatrix n) :
    (liftState V A).trace.re = A.trace.re := by
  rw [liftState, Matrix.trace_mul_comm,← Matrix.mul_assoc,hV,one_mul]

theorem trace_compress_liftState (V : Matrix m (Fin n) ℂ) (hV : Vᴴ * V = 1)
    (A : QuantumMatrix n) {P : Mat m} (hPP : P*P=P) :
    (compress P (liftState V A)).trace.re = A.trace.re - tracePair (liftState V A) (1-P) := by
  rw [tracePair_sub_right, show tracePair (liftState V A) 1 = A.trace.re from
    by rw [tracePair, mul_one,trace_liftState V hV],sub_sub_cancel,compress,Matrix.trace_mul_cycle,
    hPP,tracePair,Matrix.trace_mul_comm]

omit [Fintype m] [DecidableEq m] in
theorem liftState_dom (V : Matrix m (Fin n) ℂ) {A R : QuantumMatrix n} (h : A ≼ R) :
    liftState V A ≼ liftState V R := by
  have hh : (R-A).PosSemidef := h
  simpa only [Loewner,liftState,Matrix.mul_sub,Matrix.sub_mul] using hh.mul_mul_conjTranspose_same V

/-- Disjointness is only required inside each sector. The unused labels at
other observations carry the zero effect. -/
theorem sector_dilation (a : FiniteQuantumMeasurements d n) (sector : I → S)
    (y : S → Signal d) (U : I → Set (Signal d)) (hU : ∀ i, MeasurableSet (U i))
    (hdis : ∀ i j, i ≠ j → sector i = sector j → Disjoint (U i) (U j)) :
    ∃ V : Matrix (Option I × Fin n) (Fin n) ℂ, Vᴴ * V = 1 ∧
      ∃ P : I → Mat (Option I × Fin n),
        (∀ i, (P i).IsHermitian) ∧ (∀ i, P i * P i = P i) ∧
        (∀ i j, i ≠ j → sector i = sector j → P i * P j = 0) ∧
        ∀ i, Vᴴ * P i * V = a.bob.outcome (y (sector i)) (U i) := by
  classical
  let W s i := if sector i = s then U i else ∅
  have hm (s : S) (i : I) : MeasurableSet (W s i) := by
    unfold W
    split <;> [exact hU _; exact MeasurableSet.empty]
  have hd (s : S) : Pairwise fun i j => Disjoint (W s i) (W s j) := by
    intro i j hij
    by_cases hi : sector i = s
    · by_cases hj : sector j = s
      · simpa only [W,ite_eq_left hi,ite_eq_left hj] using hdis i j hij (hi.trans hj.symm)
      · simp [W,hj]
    · simp [W,hi]
  obtain ⟨V,hV,P,hP,hPP,ho,hr⟩ := strategy_sector_dilation a y W hm hd
  refine ⟨V,hV,fun i => P (sector i) (some i),fun i => hP _ _,fun i => hPP _ _,?_,?_⟩
  · intro i j hij hs
    dsimp only
    rw [hs]
    exact ho _ _ _ (fun he => hij (Option.some.inj he))
  · intro i
    simpa only [sectorEffect,withRemainder,W,ite_eq_left rfl] using hr (sector i) (some i)

theorem sector_lift {D U g q : ℝ} (hbound : ExactBound.{0,0} d D U) (hU : 0 ≤ U)
    (hg : 0 < g) (hg' : g ≤ 1) (hq : 0 < q) (hI : (Fintype.card I : ℝ)*g ≤ 1)
    {J : I → Type} [∀ i, Fintype (J i)] (hJ : ∀ i, (Fintype.card (J i) : ℝ)*g ≤ 1)
    (sector : I → S) (e : I → Signal d) (he : ∀ i, ‖e i‖ = 1)
    (a : FiniteQuantumMeasurements d n) (y : S → Signal d) (W : I → Set (Signal d))
    (hW : ∀ i, MeasurableSet (W i))
    (hdis : ∀ i j, i ≠ j → sector i = sector j → Disjoint (W i) (W j))
    (B : ∀ i, J i → QuantumMatrix n) (p : ∀ i, J i → ℝ)
    (hB : ∀ i j, (B i j).PosSemidef) (hdom : ∀ i j, B i j ≼ a.rho) (hp : ∀ i j, q*g ≤ p i j)
    (hleak : ∀ i j, p i j * tracePair (B i j) (1-a.bob.outcome (y (sector i)) (W i)) ≤ q*g^11)
    (htest : ∀ i j, i ≠ j → dist (e i) (e j) < D → sector i ≠ sector j →
      ∃ F : QuantumMatrix n, IsEffect F ∧
        (∀ k, p i k * tracePair (B i k) (1-F) ≤ q*g^11) ∧
        (∀ k, p j k * tracePair (B j k) F ≤ q*g^11)) :
    ∃ (m : Type) (_ : Fintype m) (_ : DecidableEq m) (V : Matrix m (Fin n) ℂ)
      (P : I → Mat m) (R : Mat m) (τ : I → Mat m),
      Vᴴ * V = 1 ∧ (∀ i, (P i).IsHermitian) ∧ (∀ i, P i * P i = P i) ∧
      (∀ i j, i ≠ j → sector i = sector j → P i * P j = 0) ∧
      R.PosSemidef ∧ liftState V a.rho ≼ R ∧ R.trace.re ≤ 1+3*g ∧
      (∑ i, (τ i).trace.re) ≤ U*(1+23*g) ∧
      (∀ i, (τ i).PosSemidef ∧ τ i ≼ R ∧
        SupportedOn (τ i) (LinearMap.range (P i).toEuclideanLin) ∧
        ∀ j, compress (P i) (liftState V (B i j)) ≼ (1+g) • τ i) ∧
      ∀ i j, p i j * tracePair (liftState V (B i j)) (1-P i) ≤ q*g^11 := by
  classical
  obtain ⟨V,hV,P,hP,hPP,ho,hr⟩ := sector_dilation a sector y W hW hdis
  have hl i j : p i j * tracePair (liftState V (B i j)) (1-P i) ≤ q*g^11 := by
    rw [liftState,tracePair_dilation,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,hV,hr]
    exact hleak i j
  have htr : (liftState V a.rho).trace.re = 1 := by rw [trace_liftState V hV,a.rho_trace]; rfl
  have h := sector_caps hbound hU hg hg' hq hI hJ sector e he (liftState V a.rho) P
    (fun i j => liftState V (B i j)) p (a.rho_positive.mul_mul_conjTranspose_same V)
    htr hP hPP ho (fun i j => (hB i j).mul_mul_conjTranspose_same V)
    (fun i j => liftState_dom V (hdom i j)) hp hl
  have ht : ∀ i j, i ≠ j → dist (e i) (e j) < D → sector i ≠ sector j →
      ∃ F : Mat (Option I × Fin n), IsEffect F ∧
        (∀ k, p i k * tracePair (liftState V (B i k)) (1-F) ≤ q*g^11) ∧
        (∀ k, p j k * tracePair (liftState V (B j k)) F ≤ q*g^11) := by
    intro i j hij he' hs
    obtain ⟨F,hF,h1,h2⟩ := htest i j hij he' hs
    refine ⟨_,lifted_effect V hV hF,fun k => ?_,fun k => ?_⟩
    · rw [liftState,(lifted_effect_trace V hV _ _).2]; exact h1 k
    · rw [liftState,(lifted_effect_trace V hV _ _).1]; exact h2 k
  obtain ⟨R,τ,hR,hd,hr',hm,hτ⟩ := h ht
  exact ⟨_,_,_,V,P,R,τ,hV,hP,hPP,ho,hR,hd,hr',hm,hτ,hl⟩

#print axioms sector_lift
end
end Journal.QuantumCaps
