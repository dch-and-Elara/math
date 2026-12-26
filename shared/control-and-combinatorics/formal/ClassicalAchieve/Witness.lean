import ClassicalAchieve.Selection
import Gaussian.OfferWidth
import LinearControl.Value

namespace Journal.ClassicalAchieve

set_option maxHeartbeats 900000
set_option maxRecDepth 4096

open Gaussian Gaussian.Threshold Filter MeasureTheory Set
open scoped ENNReal Topology

noncomputable section

variable {d : ℕ} {ι : Type} [Fintype ι] [LinearOrder ι]

def plateaux (e : ι → Signal d) (σ m t : ℝ) :=
  assigned e σ (fun _ => m) (observationScale t)

def offers (e : ι → Signal d) (σ z r t : ℝ) :=
  offered (centres e σ z (observationScale t)) (r * observationScale t)

def mass (e : ι → Signal d) (σ m t : ℝ) (i : ι) :=
  (sourceLaw d σ).real (plateaux e σ m t i)

theorem mass_limit (e : ι → Signal d) {σ m : ℝ} (hs : 1 / 2 < σ) (hm : 0 < m)
    (he : ∀ i, ‖e i‖ = 1) (hi : Function.Injective e) (i : ι) :
    Tendsto (fun t => mass e σ m t i / rareMassScale σ t) cheapLimit (𝓝 m) :=
  (assigned_mass_limit e (fun _ => m) hs he hi i hm).comp observationScale_tendsto

def baseAction (σ t : ℝ) (y : Signal d) : Signal d := Receiver.betaSlope σ t • y

def backing (σ t : ℝ) (y : Signal d) : ℝ := Posterior.observationPDF (affineSlope σ t * σ) y

theorem backing_pos (σ t : ℝ) (y : Signal d) : 0 < backing σ t y :=
  Posterior.observationPDF_pos _ _

theorem backing_measurable (σ t : ℝ) : Measurable (backing (d := d) σ t) := by
  unfold backing Posterior.observationPDF
  fun_prop

def active (e : ι → Signal d) (σ m z t : ℝ) (i : ι) (y : Signal d) : ℝ :=
  mass e σ m t i * (noiseLikelihood (y - centres e σ z (observationScale t) i)).toReal

theorem active_nonneg (e : ι → Signal d) (σ m z t : ℝ) (i : ι) (y : Signal d) :
    0 ≤ active e σ m z t i y := mul_nonneg measureReal_nonneg ENNReal.toReal_nonneg

theorem active_measurable (e : ι → Signal d) (σ m z t : ℝ) (i : ι) :
    Measurable (active e σ m z t i) := by
  unfold active
  exact measurable_const.mul (((noiseLikelihood_measurable d).comp (by fun_prop)).ennreal_toReal)

theorem beta_eq_gain (σ t : ℝ) :
    Receiver.betaSlope σ t = Posterior.gain (affineSlope σ t * σ) := by
  rw [Receiver.betaSlope, Posterior.gain, Posterior.variance, mul_pow]

theorem baseAction_measurable (σ t : ℝ) : Measurable (baseAction (d := d) σ t) := by
  unfold baseAction
  fun_prop

/-- The two-component posterior mean computed on the selected offer. -/
def mixture (e : ι → Signal d) (σ m z t : ℝ) (i : ι) (y : Signal d) : Signal d :=
  let A := backing σ t y
  let B := active e σ m z t i y
  (A / (A + B)) • baseAction σ t y +
    (B / (A + B)) • centres e σ z (observationScale t) i

theorem mixture_measurable (e : ι → Signal d) (σ m z t : ℝ) (i : ι) :
    Measurable (mixture e σ m z t i) := by
  have ha := backing_measurable (d := d) σ t
  have hb := active_measurable e σ m z t i
  have hc := baseAction_measurable (d := d) σ t
  unfold mixture
  fun_prop

def witness (e : ι → Signal d) (σ m z r t : ℝ) : DeterministicPolicy d where
  sender := patch (plateaux e σ m t) (fun x => affineSlope σ t • x)
    (fun i _ => centres e σ z (observationScale t) i)
  receiver := patch (offers e σ z r t) (baseAction σ t) (mixture e σ m z t)
  sender_measurable := patch_measurable (fun i => assigned_measurable _ _ _ _ i)
    (by fun_prop) (fun _ => measurable_const)
  receiver_measurable := patch_measurable (fun i => offered_measurable _ _ i)
    (baseAction_measurable _ _) (mixture_measurable _ _ _ _ _)

theorem sender_on {e : ι → Signal d} {σ m z r t : ℝ} {x : Signal d} {i : ι}
    (hx : x ∈ plateaux e σ m t i) :
    (witness e σ m z r t).sender x = centres e σ z (observationScale t) i :=
  patch_of_mem (assigned_disjoint e (fun _ => m) σ (observationScale t)) hx

theorem sender_off {e : ι → Signal d} {σ m z r t : ℝ} {x : Signal d}
    (hx : ∀ i, x ∉ plateaux e σ m t i) :
    (witness e σ m z r t).sender x = affineSlope σ t • x :=
  patch_of_none hx

theorem receiver_on {e : ι → Signal d} {σ m z r t : ℝ} {y : Signal d} {i : ι}
    (hy : y ∈ offers e σ z r t i) :
    (witness e σ m z r t).receiver y = mixture e σ m z t i y :=
  patch_of_mem (offered_disjoint _ _) hy

theorem receiver_off {e : ι → Signal d} {σ m z r t : ℝ} {y : Signal d}
    (hy : ∀ i, y ∉ offers e σ z r t i) :
    (witness e σ m z r t).receiver y = baseAction σ t y :=
  patch_of_none hy

omit [Fintype ι] [LinearOrder ι] in
theorem centre_norm (e : ι → Signal d) (he : ∀ i, ‖e i‖ = 1) (σ z R : ℝ) (i : ι) :
    ‖centres e σ z R i‖ = |height σ R z| := by simp [centres, norm_smul, he i]

private theorem ratio_norm {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (x : Signal d) :
    ‖(a/(a+b)) • x‖ ≤ ‖x‖ := by
  have h : 0 ≤ a+b := by linarith
  have hle : a/(a+b) ≤ 1 := by
    rcases h.eq_or_lt with h'|h'
    · rw [← h', div_zero]; norm_num
    · exact (div_le_iff₀ h').mpr (by linarith)
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg ha h)]
  exact mul_le_of_le_one_left (norm_nonneg _) hle

theorem baseAction_norm (σ t : ℝ) (y : Signal d) : ‖baseAction σ t y‖ ≤ ‖y‖ := by
  unfold baseAction Receiver.betaSlope
  rw [add_comm 1]
  exact ratio_norm (by positivity) zero_le_one _

theorem sender_norm (e : ι → Signal d) (he : ∀ i, ‖e i‖ = 1)
    (σ m z r t : ℝ) (x : Signal d) :
    ‖(witness e σ m z r t).sender x‖ ≤ |affineSlope σ t| * ‖x‖ + |height σ (observationScale t) z| := by
  classical
  by_cases hx : ∃ i, x ∈ plateaux e σ m t i
  · obtain ⟨i, hi⟩ := hx
    rw [sender_on hi, centre_norm e he]
    exact le_add_of_nonneg_left (mul_nonneg (abs_nonneg _) (norm_nonneg _))
  · rw [sender_off (not_exists.mp hx), norm_smul, Real.norm_eq_abs]
    exact le_add_of_nonneg_right (abs_nonneg _)

theorem receiver_norm (e : ι → Signal d) (he : ∀ i, ‖e i‖ = 1)
    (σ m z r t : ℝ) (y : Signal d) :
    ‖(witness e σ m z r t).receiver y‖ ≤ ‖y‖ + |height σ (observationScale t) z| := by
  classical
  by_cases hy : ∃ i, y ∈ offers e σ z r t i
  · obtain ⟨i, hi⟩ := hy
    rw [receiver_on hi]
    unfold mixture
    dsimp only
    have ha := (backing_pos σ t y).le
    have hb := active_nonneg e σ m z t i y
    apply (norm_add_le _ _).trans
    refine add_le_add ((ratio_norm ha hb _).trans (baseAction_norm _ _ _)) ?_
    rw [add_comm (backing σ t y)]
    exact (ratio_norm hb ha _).trans_eq (centre_norm e he σ z _ i)
  · rw [receiver_off (not_exists.mp hy)]
    exact (baseAction_norm _ _ _).trans (le_add_of_nonneg_right (abs_nonneg _))

theorem miss_square_bound (e : ι → Signal d) (he : ∀ i, ‖e i‖ = 1)
    (σ m z r t : ℝ) (i : ι) (n : Signal d) :
    let c := centres e σ z (observationScale t) i
    ‖c - (witness e σ m z r t).receiver (c + n)‖^2 ≤
      missBound (height σ (observationScale t) z) n := by
  intro c
  let h := height σ (observationScale t) z
  have hc : ‖c‖ = |h| := centre_norm e he _ _ _ _
  have hh : ‖c - (witness e σ m z r t).receiver (c+n)‖ ≤ 3*|h| + ‖n‖ := by
    have hm : ‖(witness e σ m z r t).receiver (c+n)‖ ≤ ‖c+n‖ + |h| :=
      receiver_norm e he _ _ _ _ _ _
    exact (norm_sub_le _ _).trans (by linarith [norm_add_le c n])
  apply (pow_le_pow_left₀ (norm_nonneg _) hh 2).trans
  change _ ≤ 18 * h^2 + 2 * ‖n‖^2
  nlinarith only [sq_nonneg (3*|h| - ‖n‖), sq_abs h]

end

end Journal.ClassicalAchieve
