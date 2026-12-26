import QuantumOrder.Matrix
import Window.Physical
import Gaussian.Pushforward

namespace Journal.QuantumOrder
open Matrix Journal.Shorting Journal.KernelBound Journal.Testing Journal.Gaussian Journal.Window
open MeasureTheory
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ENNReal
noncomputable section
variable {d : ℕ} {ι n : Type*} [Fintype ι] [Fintype n] [DecidableEq n]

def rate (c : Signal d) (H : ℝ) (z : Signal d) : ℝ → ℝ :=
  charge (noiseLikelihood z).toReal (noiseLikelihood (z-c)).toReal H

def integralRate (c : Signal d) (H : ℝ) (W : Set (Signal d)) (m : ℝ) : ℝ :=
  H^2 * (modeOverlapOn m c W).toReal

theorem rate_integrable (c : Signal d) (H : ℝ) {m : ℝ} (hm : 0 ≤ m)
    (W : Set (Signal d)) :
    IntegrableOn (fun z => rate c H z m) W ∧
    (∫ z in W, rate c H z m) = integralRate c H W m := by
  let u (z : Signal d) := overlapFactor (noiseLikelihood z).toReal (m*(noiseLikelihood (z-c)).toReal)
  have hu : Measurable u := by
    have ha := (noiseLikelihood_measurable d).ennreal_toReal
    have hb := ha.comp (measurable_id.sub (measurable_const (a := c)))
    exact (ha.mul (measurable_const.mul hb)).div (ha.add (measurable_const.mul hb))
  have hp (z : Signal d) : 0 ≤ u z ∧ u z ≤ (noiseLikelihood z).toReal := by
    rcases hm.eq_or_lt with h|h
    · simp [u,← h,overlapFactor,ENNReal.toReal_nonneg]
    · have he := mul_pos h (noise_positive (z-c))
      exact ⟨(overlapFactor_pos (noise_positive z) he).le,overlapFactor_le_left (noise_positive z) he⟩
  have hi : Integrable (fun z : Signal d => (noiseLikelihood z).toReal) :=
    integrable_toReal_of_lintegral_ne_top (noiseLikelihood_measurable d).aemeasurable
      (by rw [noiseLikelihood_integrates_to_one]; exact ENNReal.one_ne_top)
  have hi' : Integrable u := hi.mono' hu.aestronglyMeasurable (ae_of_all _ fun z => by
    rw [Real.norm_eq_abs,abs_of_nonneg (hp z).1]; exact (hp z).2)
  refine ⟨(hi'.const_mul (H^2)).restrict,?_⟩
  change (∫ z in W, H^2 * u z) = _
  rw [integral_const_mul,integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ fun z => (hp z).1) hu.aestronglyMeasurable]
  rfl

theorem integralRate_zero (c : Signal d) (H : ℝ) (W : Set (Signal d)) :
    integralRate c H W 0 = 0 := by
  rw [← (rate_integrable c H le_rfl W).2]
  simp only [rate,charge_zero,integral_zero]

section
variable [LinearOrder ι]

def orderedLoss (c : Signal d) (H : ℝ) (p b : ι → ℝ) (z : Signal d) : ℝ :=
  ∑ i, b i * step p (rate c H z) i

theorem orderedLoss_integral (c : Signal d) (H : ℝ) (p b : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (W : Set (Signal d)) :
    IntegrableOn (orderedLoss c H p b) W ∧
      (∫ z in W, orderedLoss c H p b z) = ∑ i, b i * step p (integralRate c H W) i := by
  have hm (i : ι) : 0 ≤ beforeMass p i := Finset.sum_nonneg (fun j _ => hp j)
  have ha (i : ι) := rate_integrable c H (add_nonneg (hm i) (hp i)) W
  have hb (i : ι) := rate_integrable c H (hm i) W
  have h (i : ι) (_ : i ∈ Finset.univ) :
      Integrable (fun z => b i * step p (rate c H z) i) (volume.restrict W) :=
    ((ha i).1.integrable.sub (hb i).1.integrable).const_mul _
  refine ⟨integrable_finsetSum _ h,?_⟩
  unfold orderedLoss
  rw [integral_finsetSum _ h]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [step]
  rw [integral_const_mul,integral_sub (ha i).1 (hb i).1,(ha i).2,(hb i).2]

theorem orderedLoss_nonneg (c : Signal d) (H : ℝ) (p b : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hb : ∀ i, 0 ≤ b i) (z : Signal d) :
    0 ≤ orderedLoss c H p b z := by
  refine Finset.sum_nonneg fun i _ => mul_nonneg (hb i) ?_
  have hm : 0 ≤ beforeMass p i := Finset.sum_nonneg (fun j _ => hp j)
  have hx := noise_positive z
  have hy := noise_positive (z-c)
  rw [step,rate,charge_diff hx hy.le hm (hp i)]
  have h := hp i
  positivity

theorem ordered_comparison (c : Signal d) (H : ℝ) (W : Set (Signal d)) (p b E : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) {w C β : ℝ} (hw : 0 ≤ w) (hc : 0 ≤ C)
    (hb : ∀ i, 0 ≤ b i) (hb' : ∀ i, b i ≤ w) (hm : Antitone b)
    (hs : ∀ S : Finset ι, ∑ i ∈ S, E i - β * integralRate c H W (∑ i ∈ S, p i) ≤ C) :
    ∑ i, b i * E i - β * (∫ z in W, orderedLoss c H p b z) ≤ w * C := by
  let g i := E i - β * step p (integralRate c H W) i
  have h (S : Finset ι) (hS : Initial S) : ∑ i ∈ S, g i ≤ C := by
    simp only [g, Finset.sum_sub_distrib,← Finset.mul_sum,
      initial_sum p (integralRate_zero c H W) S hS]
    exact hs S
  have he := weighted_initial g hc h Finset.univ (fun _ _ _ _ => Finset.mem_univ _)
    b w hw (fun i _ => hb i) (fun i _ => hb' i) hm
  rw [(orderedLoss_integral c H p b hp W).2,Finset.mul_sum,← Finset.sum_sub_distrib]
  refine le_trans (le_of_eq (Finset.sum_congr rfl (fun i _ => ?_))) he
  unfold g
  ring

end
end
end Journal.QuantumOrder
