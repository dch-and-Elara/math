import Network.AlignPoint
import Network.AlignPredict
noncomputable section
namespace Network.Align
open Finset Real

theorem two_sq (x y : ℝ) : (x+y)^2 ≤ 2*(x^2+y^2) := by nlinarith [sq_nonneg (x-y)]

structure Inverse (A L : ℝ) (f : ℝ → ℝ) : Prop where
  pos : 0 < A
  gain : 0 < L
  cont : Continuous f
  lip : ∀ x y, |f x - f y| ≤ L * |x-y|
  clip : ∀ x, f (φ x) = max (-A) (min A x)

private lemma clip_err {t A L : ℝ} {f : ℝ → ℝ} (h : Inverse A L f)
    (ht : 0 < t) (h1 : t ≤ 1) (x z : ℝ) :
    let b := sqrt (1-t^2)*x
    ((f (φ (b+t*z)) - f (φ b))/t - z)^2 ≤ 2/A^2 * (x^2*z^2 + z^4) := by
  intro b
  have hb : |b| ≤ |x| := by
    unfold b
    rw [abs_mul,abs_of_nonneg (sqrt_nonneg _)]
    exact mul_le_of_le_one_left (abs_nonneg _) (Real.sqrt_le_one.mpr (by nlinarith))
  have hz : |t*z| ≤ |z| := by
    rw [abs_mul,abs_of_pos ht]
    exact mul_le_of_le_one_left (abs_nonneg _) h1
  rw [h.clip,h.clip]
  by_cases hh : |x| + |z| ≤ A
  · have hx := abs_le.mp (show |b| ≤ A by linarith [abs_nonneg z])
    have hy := abs_le.mp ((abs_add_le b (t*z)).trans ((add_le_add hb hz).trans hh))
    rw [min_eq_right hy.2,max_eq_right hy.1,min_eq_right hx.2,max_eq_right hx.1,
      add_sub_cancel_left,mul_div_cancel_left₀ _ ht.ne',sub_self,zero_pow (by decide)]
    positivity
  have hu : |(max (-A) (min A (b+t*z)) - max (-A) (min A b)) / t - z| ≤ |z| := by
    rw [div_sub' ht.ne', abs_div,abs_of_pos ht, div_le_iff₀ ht]
    rw [show |z| * t = |t*z| by rw [abs_mul,abs_of_pos ht,mul_comm]]
    generalize t*z = y
    simp only [abs_le]
    have h0 := le_abs_self y
    have h2 := neg_le_abs y
    have h3 := h.pos
    simp only [min_def,max_def]
    split_ifs <;> constructor <;> linarith
  apply (sq_le_sq.mpr hu).trans
  have ha := h.pos
  have hh' : A^2 ≤ 2*(x^2+z^2) :=
    (pow_le_pow_left₀ ha.le (le_of_not_ge hh) 2).trans (by
      simpa [sq_abs] using two_sq |x| |z|)
  field_simp
  linarith only [mul_le_mul_of_nonneg_right hh' (sq_nonneg z)]

set_option maxHeartbeats 500000 in
theorem recover {t A L : ℝ} {f : ℝ → ℝ} (h : Inverse A L f)
    (ht : 0 < t) (h1 : t ≤ 1) (x z y y' k : ℝ) (hy : |y' - y| ≤ k*t) :
    let b := sqrt (1-t^2)*x
    (z - (f y' - f (φ b))/t)^2 ≤
      4*L^2*k^2 + 4*L^2*((y - φ (b+t*z))^2/t^2) + 4/A^2*(x^2*z^2+z^4) := by
  intro b
  let v := φ (b+t*z)
  have he : ((f y' - f v)/t)^2 ≤ 2*L^2*(k^2+(y-v)^2/t^2) := by
    rw [div_pow]
    have hl := h.lip y' v
    have hl' := pow_le_pow_left₀ (abs_nonneg _) hl 2
    rw [sq_abs, mul_pow,sq_abs] at hl'
    have hsq : (y'-y)^2 ≤ (k*t)^2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hy 2
    have hdiff : (y'-v)^2 ≤ 2*((k*t)^2 + (y-v)^2) := by
      linarith only [two_sq (y'-y) (y-v),hsq]
    field_simp
    linarith only [hl',mul_le_mul_of_nonneg_left hdiff (sq_nonneg L)]
  have hh : ((f v - f (φ b))/t - z)^2 ≤ 2/A^2*(x^2*z^2+z^4) := clip_err h ht h1 x z
  have hs := two_sq ((f y'-f v)/t) ((f v-f (φ b))/t - z)
  rw [← add_sub_assoc,← add_div, sub_add_sub_cancel,sub_sq_comm _ z] at hs
  change _ ≤ 4*L^2*k^2 + 4*L^2*((y-v)^2/t^2) + _
  simp only [div_eq_mul_inv] at hs he hh ⊢
  linarith only [hs,he,hh]

variable {I B : Type} [Fintype I] [Fintype B]
def approx (μ : Vec B) (J : Mat I B) (t η : ℝ) (q : Word B) (w : Vec I) : Vec B :=
  fun j => μ j + t*(J w j + η * value (q j))

theorem rounding (f : Vec I → Vec B) (t η : ℝ) (ht : 0 < t) (hη : 0 < η)
    (x z p : Vec I) :
    ∃ q : Word B, (∀ j, |approx (mean f t x) (first f t x) t η q (z-p) j - f (rot t x z) j| ≤ t*η) ∧
      weight q ≤ (2/η^2)*(residual f t x z + sq (first f t x p)) := by
  let J := first f t x
  let r (j) := (f (rot t x z) j - mean f t x j)/t - J z j
  choose q hd hw using fun j => scalar_round ((r j + J p j)/η)
  refine ⟨q, fun j => ?_, ?_⟩
  · have he : approx (mean f t x) J t η q (z-p) j - f (rot t x z) j =
        -((r j + J p j)/η - value (q j)) * (t*η) := by
      unfold approx r
      rw [map_sub,Pi.sub_apply]
      field_simp
      ring
    change |approx _ J _ _ _ _ _ - _| ≤ _
    rw [he,abs_mul,abs_neg,abs_of_pos (mul_pos ht hη)]
    exact mul_le_of_le_one_left (by positivity) (hd j)
  · change ∑ j, length (q j) ≤ (2/η^2)*((∑ j, (r j)^2)+∑ j, (J p j)^2)
    rw [← sum_add_distrib,Finset.mul_sum]
    apply sum_le_sum
    intro j _
    refine (hw j).trans ?_
    rw [div_pow]
    field_simp
    linarith only [two_sq (r j) (J p j)]

#print axioms recover
#print axioms rounding
end Network.Align