import KernelBound.KernelComparison
import Mathlib.Topology.Order.OrderClosed

namespace Journal.KernelBound

open scoped BigOperators MatrixOrder Matrix.Norms.L2Operator ComplexOrder Topology
open Filter Matrix

variable {I n : Type*} [Fintype I] [Fintype n] [DecidableEq n]

/-- Total trace of the retained steering operators. -/
def steeringMass (tau : I → Matrix n n ℂ) : ℝ := ∑ i, (tau i).trace.re

/-- The Gram kernel in Lemma 3, built from the positive square roots. -/
noncomputable def steeringGram (tau : I → Matrix n n ℂ) : Matrix I I ℝ :=
  traceGram fun i => CFC.sqrt (tau i)

theorem steeringGram_posSemidef (tau : I → Matrix n n ℂ) : (steeringGram tau).PosSemidef :=
  traceGram_posSemidef _ (fun i => (CFC.sqrt_nonneg (tau i)).posSemidef.isHermitian)

omit [Fintype I] in
theorem steeringGram_entry_nonneg (tau : I → Matrix n n ℂ) (i j : I) :
    0 ≤ steeringGram tau i j :=
  tracePair_nonneg (CFC.sqrt_nonneg (tau i)).posSemidef (CFC.sqrt_nonneg (tau j)).posSemidef

omit [Fintype I] in
theorem steeringGram_diag (tau : I → Matrix n n ℂ) (hτ : ∀ i, (tau i).PosSemidef) (i : I) :
    steeringGram tau i i = (tau i).trace.re := tracePair_sqrt_diag (hτ i)

/-- Hilbert--Schmidt Cauchy--Schwarz with the reference square root. -/
theorem steeringMass_sq_le (rho : Matrix n n ℂ) (tau : I → Matrix n n ℂ)
    (hρ : rho.PosSemidef) (hτ : ∀ i, (tau i).PosSemidef) (hdom : ∀ i, tau i ≤ rho) :
    steeringMass tau ^ 2 ≤ rho.trace.re * (∑ i, ∑ j, steeringGram tau i j) := by
  let A := fun i => CFC.sqrt (tau i)
  let S := ∑ i, A i
  let R := CFC.sqrt rho
  have hS : S.PosSemidef := by
    exact (Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) => CFC.sqrt_nonneg (tau i))).posSemidef
  have hR : R.PosSemidef := (CFC.sqrt_nonneg rho).posSemidef
  have hM : 0 ≤ steeringMass tau :=
    Finset.sum_nonneg fun i _ => (Complex.nonneg_iff.mp (hτ i).trace_nonneg).1
  have hMS : steeringMass tau ≤ tracePair S R := by
    rw [show S = ∑ i, A i from rfl, tracePair_sum_left]
    exact Finset.sum_le_sum fun i _ => trace_le_tracePair_sqrt (hτ i) (hdom i)
  have hp := (pow_le_pow_left₀ hM hMS 2).trans (tracePair_sq_le S R hS.isHermitian hR.isHermitian)
  have hsum : tracePair S S = ∑ i, ∑ j, steeringGram tau i j := by
    unfold S
    rw [tracePair_sum_left]
    exact Finset.sum_congr rfl (fun i _ => tracePair_sum_right _ _ _)
  rw [hsum, show tracePair R R = rho.trace.re from tracePair_sqrt_diag hρ, mul_comm] at hp
  exact hp

/-- Explicit error bound for the finite matrix core of Lemma 3. The error
    depends on total conflict overlap, uniformly in both finite index sets. -/
theorem finite_steering_bound (L : Matrix I I ℝ) (conflict : I → I → Prop) {F Δ : ℝ}
    (hcenter : (Matrix.of fun i j => L i j - F ^ 2).PosSemidef)
    (hdiag : ∀ i, L i i = F) (hcap : ∀ i j, L i j ≤ F)
    (hsep : ∀ i j, i ≠ j → ¬ conflict i j → L i j ≤ Δ)
    (hf₀ : 0 < F ^ 2 - Δ) (hf₁ : 0 ≤ F - Δ)
    (rho : Matrix n n ℂ) (tau : I → Matrix n n ℂ)
    (hρ : rho.PosSemidef) (hτ : ∀ i, (tau i).PosSemidef) (hdom : ∀ i, tau i ≤ rho) :
    let U := (F - Δ) / (F ^ 2 - Δ)
    steeringMass tau ≤ rho.trace.re * U +
      Real.sqrt (rho.trace.re * U * conflictMass conflict (steeringGram tau)) := by
  let G := steeringGram tau
  have hC : 0 ≤ rho.trace.re := (Complex.nonneg_iff.mp hρ.trace_nonneg).1
  have h := steeringMass_sq_le rho tau hρ hτ hdom
  obtain ⟨hl, hu⟩ := kernel_sandwich L G conflict F Δ hcenter (steeringGram_posSemidef tau)
    (steeringGram_entry_nonneg tau) hdiag hcap hsep
  have hd : (∑ i, G i i) = steeringMass tau := Finset.sum_congr rfl (fun i _ => steeringGram_diag tau hτ i)
  rw [hd] at hu
  refine mass_le_of_quadratic hC (conflictMass_nonneg conflict G (steeringGram_entry_nonneg tau))
    hf₀ hf₁ ?_
  calc
    _ ≤ (F ^ 2 - Δ) * (rho.trace.re * (∑ i, ∑ j, G i j)) :=
      mul_le_mul_of_nonneg_left h hf₀.le
    _ = rho.trace.re * ((F ^ 2 - Δ) * (∑ i, ∑ j, G i j)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hl.trans hu) hC

section Asymptotic

variable {X : Type*} {l : Filter X} {Iₜ nₜ : X → Type*}
variable [∀ t, Fintype (Iₜ t)] [∀ t, Fintype (nₜ t)] [∀ t, DecidableEq (nₜ t)]

/-- Lemma 3 with an explicit function tending to zero. Both the number of
    directions and the dimension of the matrices may vary along the filter. -/
theorem lemma3 (L : ∀ t, Matrix (Iₜ t) (Iₜ t) ℝ) (conflict : ∀ t, Iₜ t → Iₜ t → Prop)
    {F Δ : ℝ} (hf₀ : 0 < F ^ 2 - Δ) (hf₁ : 0 ≤ F - Δ)
    (hcenter : ∀ t, (Matrix.of fun i j => L t i j - F ^ 2).PosSemidef)
    (hdiag : ∀ t i, L t i i = F) (hcap : ∀ t i j, L t i j ≤ F)
    (hsep : ∀ t i j, i ≠ j → ¬ conflict t i j → L t i j ≤ Δ)
    (rho : ∀ t, Matrix (nₜ t) (nₜ t) ℂ) (tau : ∀ t, Iₜ t → Matrix (nₜ t) (nₜ t) ℂ)
    (hρ : ∀ t, (rho t).PosSemidef) (hτ : ∀ t i, (tau t i).PosSemidef)
    (hdom : ∀ t i, tau t i ≤ rho t)
    (hρlim : Tendsto (fun t => (rho t).trace.re) l (𝓝 1))
    (hconf : Tendsto (fun t => conflictMass (conflict t) (steeringGram (tau t))) l (𝓝 0)) :
    ∃ err : X → ℝ, Tendsto err l (𝓝 0) ∧
      ∀ t, steeringMass (tau t) ≤ (F - Δ) / (F ^ 2 - Δ) + err t := by
  let U := (F - Δ) / (F ^ 2 - Δ)
  let C := fun t => (rho t).trace.re
  let ε := fun t => conflictMass (conflict t) (steeringGram (tau t))
  let bound := fun t => C t * U + Real.sqrt (C t * U * ε t)
  have hCU : Tendsto (fun t => C t * U) l (𝓝 U) := by
    simpa only [one_mul] using hρlim.mul (tendsto_const_nhds (x := U))
  have hprod : Tendsto (fun t => C t * U * ε t) l (𝓝 0) := by
    simpa only [mul_zero] using hCU.mul hconf
  have hlim : Tendsto bound l (𝓝 U) := by
    simpa only [bound, Function.comp_apply, Real.sqrt_zero, add_zero] using
      hCU.add (Real.continuous_sqrt.continuousAt.tendsto.comp hprod)
  refine ⟨fun t => bound t - U, ?_, fun t => ?_⟩
  · simpa only [sub_self] using hlim.sub (tendsto_const_nhds (x := U))
  · have h := finite_steering_bound (L t) (conflict t) (hcenter t) (hdiag t) (hcap t)
      (hsep t) hf₀ hf₁ (rho t) (tau t) (hρ t) (hτ t) (hdom t)
    change steeringMass (tau t) ≤ U + (bound t - U)
    rwa [add_comm U, sub_add_cancel]

/-- A strict gap in the cap ratio gives a uniform strict mass bound eventually. -/
theorem eventually_mass_strict {M err : X → ℝ} {U b : ℝ}
    (hb : U < b) (he : Tendsto err l (𝓝 0)) (hM : ∀ t, M t ≤ U + err t) :
    ∃ gap > 0, ∀ᶠ t in l, M t ≤ b - gap := by
  let gap := (b - U) / 2
  have hg : 0 < gap := half_pos (sub_pos.mpr hb)
  refine ⟨gap, hg, ?_⟩
  filter_upwards [he.eventually_lt_const hg] with t ht
  have hm := hM t
  dsimp [gap] at ht ⊢
  linarith

end Asymptotic

end Journal.KernelBound

#print axioms Journal.KernelBound.steeringMass_sq_le
#print axioms Journal.KernelBound.finite_steering_bound
#print axioms Journal.KernelBound.lemma3
#print axioms Journal.KernelBound.eventually_mass_strict
