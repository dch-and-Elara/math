import Lenses.Overlap
import Lenses.CapGain
import Lenses.GeneralCoefficient

namespace Journal.Lenses

noncomputable section

open Set MeasureTheory Filter Matrix Journal.KernelBound
open scoped InnerProductSpace MatrixOrder Matrix.Norms.L2Operator ComplexOrder Topology

theorem cap_eq_dotCap (u : Sphere) (θ : ℝ) : sphericalCap u θ = dotCap u (Real.cos θ) := rfl

theorem area_sphericalCap (u : Sphere) (θ : ℝ) :
    sphereProb.real (sphericalCap u θ) = capArea (Real.cos θ) := dotCap_equal_area u _

theorem inner_le_of_angular_nonconflict (u v : Sphere) {a : ℝ} (ha : a ∈ Ioo 0 1)
    (h : ¬ angularConflict (Real.arccos a) u v) : ⟪(u : Space), (v : Space)⟫_ℝ ≤ 2 * a ^ 2 - 1 :=
  General.inner_le_of_angular_nonconflict (d := 1) u v ha h

/-- Section 6's parameters, including exactly the geometric hypotheses to pass
    to `spherical_lemma3_strict`. The comparison cap has angular radius `θ₀`. -/
structure StrictCapData (θ₀ : ℝ) where
  θ : ℝ
  ε : ℝ
  F : ℝ
  Δ : ℝ
  θ_pos : 0 < θ
  θ_lt : θ < θ₀
  ε_pos : 0 < ε
  area : ∀ u : Sphere, sphereProb.real (sphericalCap u (θ + ε)) = F
  area_mem : F ∈ Icc 0 1
  overlap : ∀ u v : Sphere, ¬ angularConflict θ u v →
    sphereProb.real (sphericalCap u (θ + ε) ∩ sphericalCap v (θ + ε)) ≤ Δ
  centered_pos : 0 < F ^ 2 - Δ
  reference_pos : 0 < capArea (Real.cos θ₀)
  gain : Δ * (1 - capArea (Real.cos θ₀)) < F * (F - capArea (Real.cos θ₀))

theorem StrictCapData.strict_coefficient {θ₀ : ℝ} (p : StrictCapData θ₀) :
    (p.F - p.Δ) / (p.F ^ 2 - p.Δ) < (capArea (Real.cos θ₀))⁻¹ :=
  capRatio_lt_fractional p.reference_pos p.centered_pos p.gain

/-- In dimension four, cap area grows at least linearly when the radius is
    enlarged, while the separated overlap is quadratic. This chooses the two
    radii jointly, using cosine thresholds on opposite sides of the reference. -/
theorem exists_strict_cap_data (θ₀ : ℝ) (hθ₀ : θ₀ ∈ Ioo 0 (Real.pi / 2)) :
    Nonempty (StrictCapData θ₀) := by
  obtain ⟨p⟩ := General.exists_strict_cap_data (d := 1) θ₀ hθ₀
  exact ⟨⟨p.θ, p.ε, p.F, p.Δ, p.θ_pos, p.θ_lt, p.ε_pos, p.area, p.area_mem, p.overlap,
    p.centered_pos, p.reference_pos, p.gain⟩⟩

/-- The choice of parameters at the reference angle of the Gaussian model. -/
theorem strict_cap_data_for_signal_radius {a : ℝ} (ha : 1 < a) :
    Nonempty (StrictCapData (Real.arcsin (1 / a))) := by
  have ha₀ : 0 < a := zero_lt_one.trans ha
  exact exists_strict_cap_data _ ⟨Real.arcsin_pos.mpr (div_pos zero_lt_one ha₀),
    Real.arcsin_lt_pi_div_two.mpr ((div_lt_iff₀ ha₀).mpr (by simpa using ha))⟩

/-- The four-dimensional mass bound directly from §6's geometric data.
    Only the steering-state estimates from the strategy are needed here. -/
theorem StrictCapData.steering_bound {θ₀ : ℝ} (p : StrictCapData θ₀)
    {T : Type*} {l : Filter T} {I n : T → Type*}
    [∀ t, Fintype (I t)] [∀ t, Fintype (n t)] [∀ t, DecidableEq (n t)]
    (e : ∀ t, I t → Sphere) (rho : ∀ t, Matrix (n t) (n t) ℂ)
    (tau : ∀ t, I t → Matrix (n t) (n t) ℂ)
    (hρ : ∀ t, (rho t).PosSemidef) (hτ : ∀ t i, (tau t i).PosSemidef)
    (hdom : ∀ t i, tau t i ≤ rho t) (hρlim : Tendsto (fun t => (rho t).trace.re) l (𝓝 1))
    (hconf : Tendsto (fun t => conflictMass
      (fun i j => angularConflict p.θ (e t i) (e t j)) (steeringGram (tau t))) l (𝓝 0)) :
    ∃ gap > 0, ∀ᶠ t in l, steeringMass (tau t) ≤ (capArea (Real.cos θ₀))⁻¹ - gap :=
  spherical_lemma3_strict sphereProb e p.θ p.ε p.centered_pos p.reference_pos p.gain
    (fun t i => p.area (e t i)) (fun t i j _ hj => p.overlap (e t i) (e t j) hj)
    p.area_mem rho tau hρ hτ hdom hρlim hconf

end
end Journal.Lenses

#print axioms Journal.Lenses.StrictCapData.strict_coefficient
#print axioms Journal.Lenses.exists_strict_cap_data
#print axioms Journal.Lenses.strict_cap_data_for_signal_radius
#print axioms Journal.Lenses.StrictCapData.steering_bound

