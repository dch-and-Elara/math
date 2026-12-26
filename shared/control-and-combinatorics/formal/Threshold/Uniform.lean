import Threshold.Compact
import Mathlib.Topology.Sequences
import Mathlib.Order.Filter.AtTopBot.Archimedean

namespace Journal.Gaussian.Threshold

open Filter Set
open scoped Topology BigOperators

set_option maxHeartbeats 400000 in
/-- No sequence of modes satisfying the §5 scale bounds can keep its net gain
above the optimized scalar coefficient. The weight may vary along the sequence. -/
theorem scalarComparison_sequence {R x z w : ℕ → ℝ} {σ ε ω : ℝ}
    (hσ : 1 / 2 < σ) (hε : 0 < ε) (hω : 0 < ω) (hR : Tendsto R atTop atTop)
    (hx : ∀ r > 0, ∀ᶠ n in atTop, x n / R n ^ 2 < r)
    (hz : Tendsto (fun n => z n / R n ^ 2) atTop (𝓝 0)) (hw : Tendsto w atTop (𝓝 ω)) :
    ∀ u > weightedScalarMaximum σ ω, ∀ᶠ n : ℕ in atTop,
      finiteGain σ ε (R n) (Real.exp (x n)) (z n) (w n) < u := by
  intro u hu
  have hu0 : 0 < u := ((weightedScalarMaximum_spec hσ hω).1).trans hu
  by_contra hbad
  have hb : ∃ᶠ n : ℕ in atTop, u ≤ finiteGain σ ε (R n) (Real.exp (x n)) (z n) (w n) :=
    (not_eventually.mp hbad).mono (fun _ hn => le_of_not_gt hn)
  obtain ⟨φ, hφ, hφbad⟩ := extraction_of_frequently_atTop hb
  let R' := R ∘ φ
  let x' := x ∘ φ
  let z' := z ∘ φ
  let w' := w ∘ φ
  have htφ := hφ.tendsto_atTop
  have hR' : Tendsto R' atTop atTop := hR.comp htφ
  have hx' (r : ℝ) (hr : 0 < r) : ∀ᶠ n : ℕ in atTop, x' n / R' n ^ 2 < r := htφ.eventually (hx r hr)
  have hz' : Tendsto (fun n => z' n / R' n ^ 2) atTop (𝓝 0) := hz.comp htφ
  have hw' : Tendsto w' atTop (𝓝 ω) := hw.comp htφ
  have hnet' : ∀ᶠ n : ℕ in atTop, u ≤ finiteGain σ ε (R' n) (Real.exp (x' n)) (z' n) (w' n) :=
    Eventually.of_forall hφbad
  obtain ⟨T, hT⟩ := positiveGain_compact (R := R') (x := x') (z := z') (w := w')
    hσ hε hu0 hω hR' hx' hz' hw' hnet'
  let box : Set (ℝ × ℝ) := Icc (-T) T ×ˢ Icc (-T) T
  have compactBox : IsCompact box := isCompact_Icc.prod isCompact_Icc
  have hmem : ∀ᶠ n in atTop, (x' n, z' n) ∈ box := hT.mono fun n hn => by
    unfold scalarSize at hn
    exact ⟨abs_le.mp (by linarith [abs_nonneg (z' n)]), abs_le.mp (by linarith [abs_nonneg (x' n)])⟩
  obtain ⟨p, _, ψ, hψ, hlim⟩ := compactBox.tendsto_subseq'
    (x := fun n : ℕ => (x' n, z' n)) hmem.frequently
  have htψ := hψ.tendsto_atTop
  have hxψ : Tendsto (x' ∘ ψ) atTop (𝓝 p.1) := (continuous_fst.tendsto p).comp hlim
  have hzψ : Tendsto (z' ∘ ψ) atTop (𝓝 p.2) := (continuous_snd.tendsto p).comp hlim
  have hval := finiteGain_limit_upper (R := R' ∘ ψ) (x := x' ∘ ψ) (z := z' ∘ ψ)
    (w := w' ∘ ψ) (u := u) (x₀ := p.1) (z₀ := p.2) hσ hε hω (hR'.comp htψ)
    hxψ hzψ (hw'.comp htψ) (htψ.eventually hnet')
  exact (not_le_of_gt hu) (hval.trans ((weightedScalarMaximum_spec hσ hω).2.2 _ (Real.exp_pos _) _))

/-- Uniform comparison for all masses and shifts in a sufficiently narrow
subquadratic regime. Both the mass zero case and a varying penalty multiplier
are included. The window stays a fixed positive fraction of the natural scale. -/
theorem scalarComparison_uniform {σ ε ω u : ℝ}
    (hσ : 1 / 2 < σ) (hε : 0 < ε) (hω : 0 < ω) (hu : weightedScalarMaximum σ ω < u) :
    ∃ δ > 0, ∃ R₀ : ℝ, ∀ R ≥ R₀, ∀ m z w : ℝ,
      0 ≤ m → Real.log m ≤ δ * R ^ 2 → |z| ≤ δ * R ^ 2 → |w - ω| ≤ δ →
      finiteGain σ ε R m z w < u := by
  by_contra! hbad
  let d := fun n : ℕ => ((n : ℝ) + 1)⁻¹
  have hd (n : ℕ) : 0 < d n := by dsimp [d]; positivity
  have hh (n : ℕ) := hbad (d n) (hd n) ((n : ℝ) + 1)
  choose R hR m z w hm hlog hz hw hval using hh
  have hRpos (n : ℕ) : 0 < R n := (by positivity : 0 < (n : ℝ) + 1).trans_le (hR n)
  have hRlim : Tendsto R atTop atTop := tendsto_atTop_mono hR
    (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have hdlim : Tendsto d atTop (𝓝 0) := (tendsto_inv_atTop_zero (𝕜 := ℝ)).comp
    (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have hpos (n : ℕ) : 0 < m n := by
    rcases (hm n).eq_or_lt with he | hp
    · have hh := hval n
      rw [← he, finiteGain_zero] at hh
      exact False.elim ((not_le_of_gt (((weightedScalarMaximum_spec hσ hω).1).trans hu)) hh)
    · exact hp
  let x := fun n => Real.log (m n)
  have hxlim (r : ℝ) (hr : 0 < r) : ∀ᶠ n in atTop, x n / R n ^ 2 < r := by
    filter_upwards [(tendsto_order.mp hdlim).2 r hr] with n hn
    exact ((div_le_iff₀ (sq_pos_of_pos (hRpos n))).mpr (hlog n)).trans_lt hn
  have hzlim : Tendsto (fun n => z n / R n ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n => ?_) hdlim
    simpa only [Real.norm_eq_abs, abs_div, abs_pow, sq_abs] using
      (div_le_iff₀ (sq_pos_of_pos (hRpos n))).mpr (hz n)
  have hwlim : Tendsto w atTop (𝓝 ω) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    exact squeeze_zero (fun _ => norm_nonneg _) (fun n => by simpa [Real.norm_eq_abs] using hw n) hdlim
  have hgood := scalarComparison_sequence hσ hε hω hRlim hxlim hzlim hwlim u hu
  obtain ⟨n, hn⟩ := hgood.exists
  exact (not_lt_of_ge (hval n)) (by simpa only [x, Real.exp_log (hpos n)] using hn)

theorem scalarComparison_cheapLimit {σ ε ω u : ℝ}
    (hσ : 1 / 2 < σ) (hε : 0 < ε) (hω : 0 < ω) (hu : weightedScalarMaximum σ ω < u) :
    ∃ δ > 0, ∀ᶠ t in cheapLimit, ∀ m z w : ℝ,
      0 ≤ m → Real.log m ≤ δ * observationScale t ^ 2 → |z| ≤ δ * observationScale t ^ 2 →
      |w - ω| ≤ δ → finiteGain σ ε (observationScale t) m z w < u := by
  obtain ⟨δ, hδ, R₀, h⟩ := scalarComparison_uniform hσ hε hω hu
  exact ⟨δ, hδ, (observationScale_tendsto.eventually (eventually_ge_atTop R₀)).mono fun _ ht => h _ ht⟩

end Journal.Gaussian.Threshold
