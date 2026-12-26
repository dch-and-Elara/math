import Fractional.Policy
import Gaussian.NoiseLaw
import Gaussian.QuantumValueFinite

namespace Journal.Fractional

open Journal.Gaussian MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

set_option maxRecDepth 4096
set_option maxHeartbeats 700000

private theorem actualNoiseMoment {d : ℕ} (σ : ℝ) (p : NonSignalingPolicy d) :
    (∫⁻ z, ENNReal.ofReal (‖z.1.2 - z.2.1‖ ^ 2) ∂actualLaw σ p) < ⊤ := by
  let g : Signal d → ℝ≥0∞ := fun n => ENNReal.ofReal (‖n‖ ^ 2)
  have hg : Measurable g := by dsimp [g]; fun_prop
  let f : (Signal d × Signal d) × Signal d → ℝ≥0∞ := g ∘ Prod.snd
  change (∫⁻ z, f ((z.1.1, z.2.1), z.1.2 - z.2.1) ∂actualLaw σ p) < ⊤
  rw [actualLaw_lintegral_sender_noise σ p (hg.comp measurable_snd)]
  have h : (∫⁻ n, g n * noiseLikelihood n) = ∫⁻ n, g n ∂sourceLaw d 1 := by
    rw [physical_noise_test hg]
    simp_rw [mul_comm (g _)]
  change (∫⁻ x, ∫⁻ _u, ∫⁻ n, g n * noiseLikelihood n ∂volume ∂p.senderMarginal x ∂sourceLaw d σ) < ⊤
  rw [show (∫⁻ n, g n * noiseLikelihood n) = ∫⁻ n, g n ∂sourceLaw d 1 from h]
  simpa [g] using source_secondMoment_finite d 1

/-- Square growth on the local action maps gives finite second moments under
the physical Gaussian law, for any measurable finite source rule and schedule. -/
theorem finiteMoments_of_growth {d n : ℕ} (σ : ℝ) {w : Weights n} (src : SourceRule d n)
    (schedule : Schedule d n w) (a b : Actions d n) {C : ℝ} (hC : 0 ≤ C)
    (hU : ∀ u x, ‖a.action u x‖ ^ 2 ≤ C * (1 + ‖x‖ ^ 2))
    (hV : ∀ v y, ‖b.action v y‖ ^ 2 ≤ C * (1 + ‖y‖ ^ 2)) :
    FiniteActionMoments σ (policy src schedule a b) := by
  let p := policy src schedule a b
  let K := C * (2 * C + 4)
  have hK : 0 ≤ K := by unfold K; positivity
  let f : Transcript d → ℝ≥0∞ := fun z => ENNReal.ofReal (‖z.2.1‖ ^ 2 + ‖z.2.2‖ ^ 2)
  let gx : Transcript d → ℝ≥0∞ := fun z => ENNReal.ofReal (‖z.1.1‖ ^ 2)
  let gn : Transcript d → ℝ≥0∞ := fun z => ENNReal.ofReal (‖z.1.2 - z.2.1‖ ^ 2)
  let g : Transcript d → ℝ≥0∞ := fun z => ENNReal.ofReal K * (1 + gx z + gn z)
  have hf : Measurable f := by dsimp [f]; fun_prop
  have hx : Measurable gx := by dsimp [gx]; fun_prop
  have hn : Measurable gn := by dsimp [gn]; fun_prop
  have hx1 : Measurable (fun z => 1 + gx z) := measurable_const.add hx
  have hxN : Measurable (fun z => 1 + gx z + gn z) := hx1.add hn
  have hg : Measurable g := measurable_const.mul hxN
  change (∫⁻ z, f z ∂actualLaw σ p) < ⊤
  have hdom : (∫⁻ z, f z ∂actualLaw σ p) ≤ ∫⁻ z, g z ∂actualLaw σ p := by
    dsimp only [p]
    rw [Journal.Fractional.actualLaw_lintegral σ src schedule a b hf,
      Journal.Fractional.actualLaw_lintegral σ src schedule a b hg]
    apply lintegral_mono
    intro x
    apply lintegral_mono
    intro y
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro j _
    apply mul_le_mul_of_nonneg_left _ zero_le
    apply mul_le_mul_of_nonneg_left _ zero_le
    let u := a.action i x
    let v := b.action j y
    let T := 1 + ‖x‖ ^ 2 + ‖y - u‖ ^ 2
    have hT : 1 ≤ T := by unfold T; nlinarith [sq_nonneg ‖x‖, sq_nonneg ‖y - u‖]
    have hy : ‖y‖ ≤ ‖u‖ + ‖y - u‖ := by
      convert norm_add_le u (y - u) using 2
      abel
    have hysq : ‖y‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖y - u‖ ^ 2 := by
      have h := (sq_le_sq₀ (norm_nonneg y) (by positivity : 0 ≤ ‖u‖ + ‖y - u‖)).mpr hy
      nlinarith [sq_nonneg (‖u‖ - ‖y - u‖)]
    have hu : ‖u‖ ^ 2 ≤ C * T := (hU i x).trans (mul_le_mul_of_nonneg_left (by simp [T]) hC)
    have hyt : ‖y‖ ^ 2 ≤ (2 * C + 2) * T := by
      nlinarith only [hysq, hu, show ‖y - u‖ ^ 2 ≤ T by unfold T; nlinarith [sq_nonneg ‖x‖]]
    have hv : ‖v‖ ^ 2 ≤ C * (1 + (2 * C + 2) * T) :=
      (hV j y).trans (mul_le_mul_of_nonneg_left (by linarith) hC)
    have hbound : ‖u‖ ^ 2 + ‖v‖ ^ 2 ≤ K * T := by
      unfold K
      nlinarith only [hu, hv, mul_nonneg hC (sub_nonneg.mpr hT)]
    have ht : ENNReal.ofReal T = 1 + ENNReal.ofReal (‖x‖ ^ 2) + ENNReal.ofReal (‖y - u‖ ^ 2) := by
      unfold T
      rw [ENNReal.ofReal_add (by positivity) (sq_nonneg _), ENNReal.ofReal_add zero_le_one (sq_nonneg _),
        ENNReal.ofReal_one]
    change ENNReal.ofReal (‖u‖ ^ 2 + ‖v‖ ^ 2) ≤ ENNReal.ofReal K *
      (1 + ENNReal.ofReal (‖x‖ ^ 2) + ENNReal.ofReal (‖y - u‖ ^ 2))
    rw [← ht, ← ENNReal.ofReal_mul hK]
    exact ENNReal.ofReal_le_ofReal hbound
  apply lt_of_le_of_lt hdom
  change (∫⁻ z, ENNReal.ofReal K * (1 + gx z + gn z) ∂actualLaw σ p) < ⊤
  rw [lintegral_const_mul _ hxN, lintegral_add_left hx1,
    lintegral_add_left (measurable_const (a := (1 : ℝ≥0∞))), lintegral_one, measure_univ]
  have hsource : (∫⁻ z, gx z ∂actualLaw σ p) < ⊤ := by
    unfold gx
    rw [actualLaw_source_secondMoment]
    exact source_secondMoment_finite d σ
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, hsource⟩, actualNoiseMoment σ p⟩)

/-- The decoder of §3 with `βᵢ = wᵢ`. The supplied first density is the
affine output density and `mass` is the full assigned source mass per label. -/
noncomputable def mixtureReadout {d n : ℕ} (w : Weights n) (b₀ : ℝ) (center : Fin n → Signal d)
    (mass : Fin n → ℝ) (p₀ : Signal d → ℝ) (hp₀ : Measurable p₀) : Actions d n where
  action := fun v => match v with
    | none => fun y => b₀ • y
    | some i => fun y =>
      let A := w.mass i * p₀ y
      let B := w.mass i * mass i * (noiseLikelihood (y - center i)).toReal
      (A / (A + B)) • (b₀ • y) + (B / (A + B)) • center i
  measurable_action := by
    intro o
    cases o with
    | none => change Measurable (fun y : Signal d => b₀ • y); fun_prop
    | some i =>
      have hL : Measurable (fun y : Signal d => (noiseLikelihood (y - center i)).toReal) :=
        ((noiseLikelihood_measurable d).comp (measurable_id.sub measurable_const)).ennreal_toReal
      have hA : Measurable (fun y => w.mass i * p₀ y) := measurable_const.mul hp₀
      have hB : Measurable (fun y : Signal d => w.mass i * mass i * (noiseLikelihood (y - center i)).toReal) :=
        measurable_const.mul hL
      have hb : Measurable (fun y : Signal d => b₀ • y) := by fun_prop
      have hc : Measurable (fun _ : Signal d => center i) := measurable_const
      exact ((hA.div (hA.add hB)).smul hb).add ((hB.div (hA.add hB)).smul hc)

noncomputable def plateauMixturePolicy {d n : ℕ} (w : Weights n) (src : SourceRule d n)
    (a₀ b₀ : ℝ) (center : Fin n → Signal d) (r : ℝ) (mass : Fin n → ℝ)
    (p₀ : Signal d → ℝ) (hp₀ : Measurable p₀) : NonSignalingPolicy d :=
  plateauPolicy w src a₀ center r (mixtureReadout w b₀ center mass p₀ hp₀)

private theorem ratio_le_one {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a / (a + b) ∧ a / (a + b) ≤ 1 := by
  have h := add_nonneg ha hb
  refine ⟨div_nonneg ha h, ?_⟩
  rcases h.eq_or_lt with h | h
  · simp [← h]
  · exact (div_le_iff₀ h).mpr (by linarith)

private theorem mixtureReadout_norm {d n : ℕ} (w : Weights n) (b₀ : ℝ) (center : Fin n → Signal d)
    (mass : Fin n → ℝ) (p₀ : Signal d → ℝ) (hp₀ : Measurable p₀) (hp : ∀ y, 0 ≤ p₀ y)
    (hm : ∀ i, 0 ≤ mass i) {H : ℝ} (hH : 0 ≤ H) (hc : ∀ i, ‖center i‖ ≤ H)
    (v : Outcome n) (y : Signal d) : ‖(mixtureReadout w b₀ center mass p₀ hp₀).action v y‖ ≤ |b₀| * ‖y‖ + H := by
  cases v with
  | none =>
    change ‖b₀ • y‖ ≤ _
    rw [norm_smul, Real.norm_eq_abs]
    exact le_add_of_nonneg_right hH
  | some i =>
    let A := w.mass i * p₀ y
    let B := w.mass i * mass i * (noiseLikelihood (y - center i)).toReal
    have ha : 0 ≤ A := mul_nonneg (w.nonneg i) (hp y)
    have hb : 0 ≤ B := mul_nonneg (mul_nonneg (w.nonneg i) (hm i)) ENNReal.toReal_nonneg
    have hA := ratio_le_one ha hb
    have hB : 0 ≤ B / (A + B) ∧ B / (A + B) ≤ 1 := by simpa [add_comm] using ratio_le_one hb ha
    change ‖(A / (A + B)) • (b₀ • y) + (B / (A + B)) • center i‖ ≤ _
    apply (norm_add_le _ _).trans
    refine add_le_add ?_ ?_
    · simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg hA.1]
      exact mul_le_of_le_one_left (mul_nonneg (abs_nonneg _) (norm_nonneg _)) hA.2
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hB.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) hB.2).trans (hc i)

private theorem square_growth {d : ℕ} {C H b : ℝ} (hH : 0 ≤ H) (hb : 2 * b ^ 2 ≤ C)
    (hHC : 2 * H ^ 2 ≤ C) {x v : Signal d} (hn : ‖v‖ ≤ |b| * ‖x‖ + H) :
    ‖v‖ ^ 2 ≤ C * (1 + ‖x‖ ^ 2) := by
  calc
    _ ≤ (|b| * ‖x‖ + H) ^ 2 := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hn
    _ ≤ 2 * (|b| * ‖x‖) ^ 2 + 2 * H ^ 2 := by nlinarith only [sq_nonneg (|b| * ‖x‖ - H)]
    _ = 2 * b ^ 2 * ‖x‖ ^ 2 + 2 * H ^ 2 := by rw [mul_pow, sq_abs]; ring
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right hb (sq_nonneg ‖x‖), hHC]

theorem plateauMixturePolicy_finiteMoments {d n : ℕ} (σ : ℝ) (w : Weights n) (src : SourceRule d n)
    (a₀ b₀ : ℝ) (center : Fin n → Signal d) (r : ℝ) (mass : Fin n → ℝ)
    (p₀ : Signal d → ℝ) (hp₀ : Measurable p₀) (hp : ∀ y, 0 ≤ p₀ y) (hm : ∀ i, 0 ≤ mass i) :
    FiniteActionMoments σ (plateauMixturePolicy w src a₀ b₀ center r mass p₀ hp₀) := by
  let H : ℝ := ∑ i : Fin n, ‖center i‖
  let C := 2 * (a₀ ^ 2 + b₀ ^ 2 + H ^ 2)
  have hH : 0 ≤ H := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hc (i : Fin n) : ‖center i‖ ≤ H :=
    Finset.single_le_sum (fun j _ => norm_nonneg (center j)) (Finset.mem_univ i)
  have hC : 0 ≤ C := by unfold C; positivity
  have ha : 2 * a₀ ^ 2 ≤ C := by unfold C; nlinarith [sq_nonneg b₀, sq_nonneg H]
  have hb : 2 * b₀ ^ 2 ≤ C := by unfold C; nlinarith [sq_nonneg a₀, sq_nonneg H]
  have hCH : 2 * H ^ 2 ≤ C := by unfold C; nlinarith [sq_nonneg a₀, sq_nonneg b₀]
  unfold plateauMixturePolicy plateauPolicy
  apply finiteMoments_of_growth σ _ _ _ _ hC
  · intro u x
    apply square_growth hH ha hCH
    cases u with
    | none =>
      change ‖a₀ • x‖ ≤ _
      rw [norm_smul, Real.norm_eq_abs]
      exact le_add_of_nonneg_right hH
    | some i =>
      change ‖center i‖ ≤ _
      exact (hc i).trans (le_add_of_nonneg_left (mul_nonneg (abs_nonneg _) (norm_nonneg _)))
  · intro v y
    exact square_growth hH hb hCH (mixtureReadout_norm w b₀ center mass p₀ hp₀ hp hm hH hc v y)

theorem nonsignalingValue_le_plateauMixturePolicy {d n : ℕ} (σ t : ℝ) (w : Weights n)
    (src : SourceRule d n) (a₀ b₀ : ℝ) (center : Fin n → Signal d) (r : ℝ) (mass : Fin n → ℝ)
    (p₀ : Signal d → ℝ) (hp₀ : Measurable p₀) (hp : ∀ y, 0 ≤ p₀ y) (hm : ∀ i, 0 ≤ mass i) :
    nonsignalingValue d σ t ≤ policyCost σ t (plateauMixturePolicy w src a₀ b₀ center r mass p₀ hp₀) := by
  let p : NonSignalingPolicy d := plateauMixturePolicy w src a₀ b₀ center r mass p₀ hp₀
  let q : {q : NonSignalingPolicy d // FiniteActionMoments σ q} :=
    ⟨p, plateauMixturePolicy_finiteMoments σ w src a₀ b₀ center r mass p₀ hp₀ hp hm⟩
  change (⨅ r : {r : NonSignalingPolicy d // FiniteActionMoments σ r}, policyCost σ t r.val) ≤
    policyCost σ t q.val
  exact iInf_le (fun r : {r : NonSignalingPolicy d // FiniteActionMoments σ r} => policyCost σ t r.val) q

#print axioms finiteMoments_of_growth
#print axioms plateauMixturePolicy_finiteMoments
#print axioms nonsignalingValue_le_plateauMixturePolicy

end Journal.Fractional
