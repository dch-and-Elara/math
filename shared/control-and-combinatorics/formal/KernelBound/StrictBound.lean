import KernelBound.CapKernel
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

namespace Journal.KernelBound

open MeasureTheory Filter Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator ComplexOrder Topology InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The inner-product and angular descriptions of the same closed cap. -/
theorem mem_sphericalCap_iff_angle (e z : UnitSphere E) {r : ℝ}
    (hr : 0 ≤ r) (hrπ : r ≤ Real.pi) :
    z ∈ sphericalCap e r ↔ InnerProductGeometry.angle (e : E) (z : E) ≤ r := by
  have he : ‖(e : E)‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using e.property
  have hz : ‖(z : E)‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using z.property
  have ha : |⟪(e : E), (z : E)⟫_ℝ| ≤ 1 := by
    simpa only [he, hz, mul_one] using abs_real_inner_le_norm (e : E) (z : E)
  have hcos := Real.cos_arccos (abs_le.mp ha).1 (abs_le.mp ha).2
  change Real.cos r ≤ ⟪(e : E), (z : E)⟫_ℝ ↔ _
  rw [InnerProductGeometry.angle, he, hz, mul_one, div_one]
  have hrange : Real.arccos ⟪(e : E), (z : E)⟫_ℝ ∈ Set.Icc 0 Real.pi :=
    ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
  calc
    Real.cos r ≤ ⟪(e : E), (z : E)⟫_ℝ ↔
        Real.cos r ≤ Real.cos (Real.arccos ⟪(e : E), (z : E)⟫_ℝ) := by rw [hcos]
    _ ↔ _ := Real.strictAntiOn_cos.le_iff_ge ⟨hr, hrπ⟩ hrange

/-- The probability measure obtained by normalizing the radial image of Haar
    volume on a nonempty finite-dimensional unit sphere. -/
noncomputable def normalizedSphere (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasureSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    [(volume : Measure E).IsAddHaarMeasure] [Nonempty (UnitSphere E)] :
    ProbabilityMeasure (UnitSphere E) :=
  FiniteMeasure.normalize (⟨(volume : Measure E).toSphere, inferInstance⟩ : FiniteMeasure (UnitSphere E))

variable [MeasurableSpace E] [BorelSpace E]
variable {T : Type*} {l : Filter T} {I n : T → Type*}
variable [∀ t, Fintype (I t)] [∀ t, Fintype (n t)] [∀ t, DecidableEq (n t)]

/-- The spherical Lemma 3 bound is eventually separated by a positive constant
    from the fractional cap coefficient when the cap area gain beats overlap. -/
theorem spherical_lemma3_strict (μ : Measure (UnitSphere E)) [IsProbabilityMeasure μ]
    (e : ∀ t, I t → UnitSphere E) (θ ε : ℝ) {F Δ f : ℝ}
    (hf₀ : 0 < F ^ 2 - Δ) (hf : 0 < f) (hgain : Δ * (1 - f) < F * (F - f))
    (harea : ∀ t i, μ.real (sphericalCap (e t i) (θ + ε)) = F)
    (hsep : ∀ t i j, i ≠ j → ¬ angularConflict θ (e t i) (e t j) →
      μ.real (sphericalCap (e t i) (θ + ε) ∩ sphericalCap (e t j) (θ + ε)) ≤ Δ)
    (hF : F ∈ Set.Icc (0 : ℝ) 1)
    (rho : ∀ t, Matrix (n t) (n t) ℂ) (tau : ∀ t, I t → Matrix (n t) (n t) ℂ)
    (hρ : ∀ t, (rho t).PosSemidef) (hτ : ∀ t i, (tau t i).PosSemidef)
    (hdom : ∀ t i, tau t i ≤ rho t) (hρlim : Tendsto (fun t => (rho t).trace.re) l (𝓝 1))
    (hconf : Tendsto (fun t => conflictMass (fun i j => angularConflict θ (e t i) (e t j))
      (steeringGram (tau t))) l (𝓝 0)) :
    ∃ gap > 0, ∀ᶠ t in l, steeringMass (tau t) ≤ f⁻¹ - gap := by
  obtain ⟨err, he, hm⟩ := spherical_lemma3 μ e θ ε hf₀ harea hsep hF rho tau hρ hτ hdom hρlim hconf
  exact eventually_mass_strict (capRatio_lt_fractional hf hf₀ hgain) he hm

end Journal.KernelBound

#print axioms Journal.KernelBound.mem_sphericalCap_iff_angle
#print axioms Journal.KernelBound.normalizedSphere
#print axioms Journal.KernelBound.spherical_lemma3_strict
