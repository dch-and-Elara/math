import Lenses.GeneralOverlap
import Lenses.GeneralGain
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

namespace Journal.Lenses.General

noncomputable section

open Set MeasureTheory Filter Matrix Journal.KernelBound
open scoped InnerProductSpace MatrixOrder Matrix.Norms.L2Operator ComplexOrder Topology

variable {d : ℕ}

theorem cap_eq_dotCap (u : (Sphere d)) (θ : ℝ) : sphericalCap u θ = dotCap u (Real.cos θ) := rfl

theorem area_sphericalCap (u : (Sphere d)) (θ : ℝ) :
    (sphereProb d).real (sphericalCap u θ) = capArea d (Real.cos θ) := dotCap_equal_area u _

/-- Enlargement of the angular radius gives a uniform linear area gain at
    every reference angle strictly inside the first quadrant. -/
theorem angular_capArea_linear_gain {θ : ℝ} (hθ : θ ∈ Ioo 0 (Real.pi / 2)) :
    ∃ C > 0, ∀ ε > 0, θ + ε < Real.pi / 2 →
      C * ε ≤ capArea d (Real.cos (θ + ε)) - capArea d (Real.cos θ) := by
  have hc : Real.cos θ ∈ Ioo 0 1 := ⟨Real.cos_pos_of_mem_Ioo
    ⟨by linarith [Real.pi_pos, hθ.1], hθ.2⟩, by
    simpa only [Real.cos_zero] using Real.cos_lt_cos_of_nonneg_of_le_pi (x := 0) le_rfl
      (by linarith [Real.pi_pos, hθ.2]) hθ.1⟩
  obtain ⟨C, hC, hg⟩ := capArea_linear_gain (d := d) hc
  have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [Real.pi_pos, hθ.2])
  refine ⟨C * (2 * Real.sin θ / Real.pi), by positivity, ?_⟩
  intro ε hε hθε
  have hcos : Real.cos (θ + ε) ∈ Ioo 0 (Real.cos θ) :=
    ⟨Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hθ.1], hθε⟩,
      Real.cos_lt_cos_of_nonneg_of_le_pi hθ.1.le (by linarith [Real.pi_pos]) (by linarith)⟩
  have hsin : Real.sin θ ≤ Real.sin (θ + ε / 2) :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos, hθ.1]) (by linarith) (by linarith)
  have hεsin : ε / Real.pi ≤ Real.sin (ε / 2) := by
    simpa using Real.mul_le_sin (x := ε / 2) (by positivity) (by linarith [hθ.1])
  have hid : Real.cos θ - Real.cos (θ + ε) =
      2 * Real.sin (θ + ε / 2) * Real.sin (ε / 2) := by
    rw [Real.cos_sub_cos, show (θ + (θ + ε)) / 2 = θ + ε / 2 by ring,
      show (θ - (θ + ε)) / 2 = -(ε / 2) by ring, Real.sin_neg]
    ring
  calc
    _ = C * ((2 * Real.sin θ) * (ε / Real.pi)) := by ring
    _ ≤ C * (2 * Real.sin (θ + ε / 2) * Real.sin (ε / 2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left hsin (by norm_num))
        hεsin (by positivity) (mul_nonneg (by norm_num) (hs.le.trans hsin))) hC.le
    _ = C * (Real.cos θ - Real.cos (θ + ε)) := by rw [hid]
    _ ≤ _ := hg _ hcos

theorem inner_le_of_angular_nonconflict (u v : (Sphere d)) {a : ℝ} (ha : a ∈ Ioo 0 1)
    (h : ¬ angularConflict (Real.arccos a) u v) : ⟪(u : (Space d)), (v : (Space d))⟫_ℝ ≤ 2 * a ^ 2 - 1 := by
  have hp : 0 ≤ Real.arccos a := Real.arccos_nonneg _
  have hπ : Real.arccos a ≤ Real.pi / 2 := Real.arccos_le_pi_div_two.mpr ha.1.le
  have hi : |⟪(u : (Space d)), (v : (Space d))⟫_ℝ| ≤ 1 := by
    simpa only [unit_norm, mul_one] using abs_real_inner_le_norm (u : (Space d)) (v : (Space d))
  change ¬ InnerProductGeometry.angle (u : (Space d)) (v : (Space d)) < 2 * Real.arccos a at h
  rw [InnerProductGeometry.angle, unit_norm, unit_norm, mul_one, div_one] at h
  have hc := Real.cos_le_cos_of_nonneg_of_le_pi (by linarith : 0 ≤ 2 * Real.arccos a)
    (Real.arccos_le_pi _) (le_of_not_gt h)
  rw [Real.cos_arccos (abs_le.mp hi).1 (abs_le.mp hi).2, Real.cos_two_mul,
    Real.cos_arccos (by linarith [ha.1]) ha.2.le] at hc
  exact hc

/-- An explicit angular overlap estimate. The thin and transverse factors give
    order `ε ^ ((d + 3) / 2)` in ambient dimension `d + 3`. -/
theorem angular_overlap_le (u v : Sphere d) {θ ε aₘ k : ℝ}
    (hθ : θ ∈ Ioo 0 (Real.pi / 2)) (hε : 0 ≤ ε) (hr : θ + ε < Real.pi / 2)
    (haₘ : 0 < aₘ) (haθ : aₘ ≤ Real.cos θ)
    (hk : 0 < k) (hkθ : k ^ 2 ≤ 1 - (Real.cos θ) ^ 2)
    (hsep : ¬ angularConflict θ u v) :
    (sphereProb d).real (sphericalCap u (θ + ε) ∩ sphericalCap v (θ + ε)) ≤
      (4 * (ε / k) * (2 * √(2 * ε / aₘ)) ^ (d + 1)) / ballMass d := by
  let a := Real.cos θ
  let b := Real.cos (θ + ε)
  have ha : a ∈ Ioo 0 1 := ⟨haₘ.trans_le haθ, by
    have hc := Real.cos_lt_cos_of_nonneg_of_le_pi (x := 0) le_rfl
      (by linarith [Real.pi_pos, hθ.2]) hθ.1
    simpa only [a, Real.cos_zero] using hc⟩
  have hb : 0 < b := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hθ.1], hr⟩
  have hba : b ≤ a := Real.cos_le_cos_of_nonneg_of_le_pi hθ.1.le (by linarith [Real.pi_pos]) (by linarith)
  have hab : a - b ≤ ε := by
    have hc := Real.abs_cos_sub_cos_le θ (θ + ε)
    change |a - b| ≤ |θ - (θ + ε)| at hc
    rwa [abs_of_nonneg (sub_nonneg.mpr hba), show θ - (θ + ε) = -ε by ring,
      abs_neg, abs_of_nonneg hε] at hc
  have hcr : Real.arccos a = θ := Real.arccos_cos hθ.1.le (by linarith [Real.pi_pos, hθ.2])
  have hsep' : ¬ angularConflict (Real.arccos a) u v := by rwa [hcr]
  have hroot : min 1 (√(2 * (a - b) / a)) ≤ √(2 * ε / aₘ) := by
    apply (min_le_right _ _).trans
    apply Real.sqrt_le_sqrt
    calc
      _ ≤ 2 * ε / a := div_le_div_of_nonneg_right (by linarith) ha.1.le
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) haₘ haθ
  rw [cap_eq_dotCap, cap_eq_dotCap]
  refine (lens_overlap_le u v hb hba hk hkθ (inner_le_of_angular_nonconflict u v ha hsep')).trans ?_
  apply div_le_div_of_nonneg_right _ (ballMass_pos (d := d)).le
  gcongr

/-- Section 6's parameters, including exactly the geometric hypotheses to pass
    to `spherical_lemma3_strict`. The comparison cap has angular radius `θ₀`. -/
structure StrictCapData (d : ℕ) (θ₀ : ℝ) where
  θ : ℝ
  ε : ℝ
  F : ℝ
  Δ : ℝ
  θ_pos : 0 < θ
  θ_lt : θ < θ₀
  ε_pos : 0 < ε
  area : ∀ u : (Sphere d), (sphereProb d).real (sphericalCap u (θ + ε)) = F
  area_mem : F ∈ Icc 0 1
  overlap : ∀ u v : (Sphere d), ¬ angularConflict θ u v →
    (sphereProb d).real (sphericalCap u (θ + ε) ∩ sphericalCap v (θ + ε)) ≤ Δ
  centered_pos : 0 < F ^ 2 - Δ
  reference_pos : 0 < capArea d (Real.cos θ₀)
  gain : Δ * (1 - capArea d (Real.cos θ₀)) < F * (F - capArea d (Real.cos θ₀))

theorem StrictCapData.strict_coefficient {θ₀ : ℝ} (p : StrictCapData d θ₀) :
    (p.F - p.Δ) / (p.F ^ 2 - p.Δ) < (capArea d (Real.cos θ₀))⁻¹ :=
  capRatio_lt_fractional p.reference_pos p.centered_pos p.gain

/-- For dimension at least three, cap area grows at least linearly when the radius is
    enlarged, while the separated overlap is superlinear. This chooses the two
    radii jointly, using cosine thresholds on opposite sides of the reference. -/
theorem exists_strict_cap_data (θ₀ : ℝ) (hθ₀ : θ₀ ∈ Ioo 0 (Real.pi / 2)) :
    Nonempty (StrictCapData d θ₀) := by
  let a₀ := Real.cos θ₀
  have ha₀ : a₀ ∈ Ioo 0 1 := ⟨Real.cos_pos_of_mem_Ioo
    ⟨by linarith [Real.pi_pos, hθ₀.1], hθ₀.2⟩, by
    have hc := Real.cos_lt_cos_of_nonneg_of_le_pi (x := 0) le_rfl
      (by linarith [Real.pi_pos, hθ₀.2]) hθ₀.1
    simpa only [Real.cos_zero] using hc⟩
  let A := (a₀ + 1) / 2
  have hA : A ∈ Ioo 0 1 := ⟨by dsimp [A]; linarith [ha₀.1], by dsimp [A]; linarith [ha₀.2]⟩
  let k := √(1 - A ^ 2)
  have hk : 0 < k := Real.sqrt_pos_of_pos (by nlinarith [mul_pos hA.1 (sub_pos.mpr hA.2)])
  have hroot : 0 < √a₀ := Real.sqrt_pos_of_pos ha₀.1
  let K := 4 * (2 / k) * (2 ^ d * (4 / √a₀)) / ballMass d
  have hK : 0 < K := by
    have hball := ballMass_pos (d := d)
    dsimp [K]
    positivity
  let f := capArea d a₀
  have hf : 0 < f := capArea_pos ha₀
  have hf1 : f ≤ 1 := (capArea_mem_Icc a₀).2
  obtain ⟨C, hC, hCgain⟩ := capArea_linear_gain ha₀
  obtain ⟨s, hs, hslt⟩ := exists_between (lt_min zero_lt_one (lt_min ha₀.1
    (lt_min (half_pos (sub_pos.mpr ha₀.2)) (div_pos (mul_pos hf hC) hK))))
  have hs1 : s < 1 := hslt.trans_le (min_le_left _ _)
  have hs' : s < min a₀ (min ((1 - a₀) / 2) (f * C / K)) := hslt.trans_le (min_le_right _ _)
  let δ := s ^ 2
  have hδ : 0 < δ := pow_pos hs _
  have hδs : δ ≤ s := by dsimp [δ]; nlinarith [mul_nonneg hs.le (sub_nonneg.mpr hs1.le)]
  have hδa : δ < a₀ := hδs.trans_lt (hs'.trans_le (min_le_left _ _))
  have hδA : δ < (1 - a₀) / 2 := hδs.trans_lt
    (hs'.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  have hsK : s < f * C / K := hs'.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  let a := a₀ + δ
  let b := a₀ - δ
  have haA : a ≤ A := by dsimp [a, A]; linarith
  have ha : a ∈ Ioo 0 1 := ⟨by dsimp [a]; linarith [ha₀.1], haA.trans_lt hA.2⟩
  have hb : b ∈ Ioo 0 a₀ := ⟨sub_pos.mpr hδa, sub_lt_self _ hδ⟩
  have hb' : b ∈ Ioo 0 1 := ⟨hb.1, hb.2.trans ha₀.2⟩
  have hba : b ≤ a := by dsimp [a, b]; linarith
  let θ := Real.arccos a
  let ε := Real.arccos b - θ
  let F := capArea d b
  let Δ := K * s ^ 3
  have hθ : 0 < θ := Real.arccos_pos.mpr ha.2
  have hθ₀eq : Real.arccos a₀ = θ₀ := Real.arccos_cos hθ₀.1.le (by linarith [hθ₀.2, Real.pi_pos])
  have hθlt : θ < θ₀ := by
    rw [← hθ₀eq]
    exact Real.arccos_lt_arccos (by linarith [ha₀.1]) (by dsimp [a]; linarith) ha.2.le
  have hε : 0 < ε := by
    exact sub_pos.mpr (Real.arccos_lt_arccos (by linarith [hb.1]) (by dsimp [a, b]; linarith) ha.2.le)
  have hcos : Real.cos (θ + ε) = b := by
    dsimp only [ε]
    rw [add_sub_cancel, Real.cos_arccos (by linarith [hb.1]) hb'.2.le]
  have hΔ₀ : 0 ≤ Δ := mul_nonneg hK.le (pow_nonneg hs.le _)
  have hgain₀ : C * δ ≤ F - f := by simpa only [b, sub_sub_cancel] using hCgain b hb
  have hFf : f ≤ F := by linarith [mul_pos hC hδ]
  have hΔ : Δ < f * (F - f) := by
    have he := mul_lt_mul_of_pos_right ((lt_div_iff₀ hK).mp hsK) hδ
    have hd : Δ < f * (C * δ) := by
      dsimp [Δ, δ] at he ⊢
      nlinarith
    exact hd.trans_le (mul_le_mul_of_nonneg_left hgain₀ hf.le)
  have hΔF : Δ < F * (F - f) :=
    hΔ.trans_le (mul_le_mul_of_nonneg_right hFf (sub_nonneg.mpr hFf))
  have hf₀ : 0 < F ^ 2 - Δ := by nlinarith [mul_nonneg (capArea_mem_Icc (d := d) b).1 hf.le]
  have hgain : Δ * (1 - f) < F * (F - f) :=
    (mul_le_of_le_one_right hΔ₀ (sub_le_self _ hf.le)).trans_lt hΔF
  refine ⟨⟨θ, ε, F, Δ, hθ, hθlt, hε, ?_, capArea_mem_Icc b, ?_, hf₀, hf, hgain⟩⟩
  · intro u
    rw [area_sphericalCap, hcos]
  · intro u v huv
    rw [cap_eq_dotCap, cap_eq_dotCap, hcos]
    have hkA : k ^ 2 ≤ 1 - a ^ 2 := by
      rw [show k ^ 2 = 1 - A ^ 2 from Real.sq_sqrt (by nlinarith [mul_pos hA.1 (sub_pos.mpr hA.2)])]
      have := (sq_le_sq₀ ha.1.le hA.1.le).mpr haA
      linarith
    apply (lens_overlap_le u v hb.1 hba hk hkA (inner_le_of_angular_nonconflict u v ha huv)).trans
    have han : a₀ ≤ a := le_add_of_nonneg_right hδ.le
    have hab : a - b = 2 * s ^ 2 := by dsimp [a, b, δ]; ring
    let r := min 1 (√(2 * (a - b) / a))
    have hr : 0 ≤ r := le_min zero_le_one (Real.sqrt_nonneg _)
    have hr1 : r ≤ 1 := min_le_left _ _
    have hrr : r ≤ (2 / √a₀) * s := by
      apply (min_le_right _ _).trans
      apply (sq_le_sq₀ (Real.sqrt_nonneg _) (mul_nonneg (div_nonneg (by norm_num) hroot.le) hs.le)).mp
      rw [Real.sq_sqrt (div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hba)) ha.1.le),
        mul_pow, div_pow, Real.sq_sqrt ha₀.1.le, hab]
      calc
        _ ≤ (2 * (2 * s ^ 2)) / a₀ := div_le_div_of_nonneg_left (by positivity) ha₀.1 han
        _ = _ := by ring
    have hp : (2 * r) ^ (d + 1) ≤ 2 ^ d * ((4 / √a₀) * s) := by
      rw [pow_succ]
      apply mul_le_mul
      · exact pow_le_pow_left₀ (by positivity) (by linarith) d
      · calc
          2 * r ≤ 2 * ((2 / √a₀) * s) := by linarith
          _ = (4 / √a₀) * s := by ring
      · positivity
      · positivity
    change (4 * ((a - b) / k) * (2 * r) ^ (d + 1)) / ballMass d ≤ Δ
    rw [hab]
    calc
      _ ≤ (4 * ((2 * s ^ 2) / k) * (2 ^ d * ((4 / √a₀) * s))) / ballMass d :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hp (by positivity)) (ballMass_pos (d := d)).le
      _ = Δ := by dsimp [Δ, K]; ring

/-- The choice of parameters at the reference angle of the Gaussian model. -/
theorem strict_cap_data_for_signal_radius {a : ℝ} (ha : 1 < a) :
    Nonempty (StrictCapData d (Real.arcsin (1 / a))) := by
  have ha₀ : 0 < a := zero_lt_one.trans ha
  exact exists_strict_cap_data _ ⟨Real.arcsin_pos.mpr (div_pos zero_lt_one ha₀),
    Real.arcsin_lt_pi_div_two.mpr ((div_lt_iff₀ ha₀).mpr (by simpa using ha))⟩

/-- The mass bound in dimension at least three directly from §6's geometric data.
    Only the steering-state estimates from the strategy are needed here. -/
theorem StrictCapData.steering_bound {θ₀ : ℝ} (p : StrictCapData d θ₀)
    {T : Type*} {l : Filter T} {I n : T → Type*}
    [∀ t, Fintype (I t)] [∀ t, Fintype (n t)] [∀ t, DecidableEq (n t)]
    (e : ∀ t, I t → (Sphere d)) (rho : ∀ t, Matrix (n t) (n t) ℂ)
    (tau : ∀ t, I t → Matrix (n t) (n t) ℂ)
    (hρ : ∀ t, (rho t).PosSemidef) (hτ : ∀ t i, (tau t i).PosSemidef)
    (hdom : ∀ t i, tau t i ≤ rho t) (hρlim : Tendsto (fun t => (rho t).trace.re) l (𝓝 1))
    (hconf : Tendsto (fun t => conflictMass
      (fun i j => angularConflict p.θ (e t i) (e t j)) (steeringGram (tau t))) l (𝓝 0)) :
    ∃ gap > 0, ∀ᶠ t in l, steeringMass (tau t) ≤ (capArea d (Real.cos θ₀))⁻¹ - gap :=
  spherical_lemma3_strict (sphereProb d) e p.θ p.ε p.centered_pos p.reference_pos p.gain
    (fun t i => p.area (e t i)) (fun t i j _ hj => p.overlap (e t i) (e t j) hj)
    p.area_mem rho tau hρ hτ hdom hρlim hconf

end
end Journal.Lenses.General

#print axioms Journal.Lenses.General.StrictCapData.strict_coefficient
#print axioms Journal.Lenses.General.exists_strict_cap_data
#print axioms Journal.Lenses.General.strict_cap_data_for_signal_radius
#print axioms Journal.Lenses.General.StrictCapData.steering_bound
#print axioms Journal.Lenses.General.angular_overlap_le
#print axioms Journal.Lenses.General.angular_capArea_linear_gain

