import Article.Cube

namespace ReadOnce
open Finset
noncomputable section
set_option maxHeartbeats 800000
variable {A B : Cube}

def avg (f : Func A) := (∑ x, f x) / A.vol
def hat (f : Func A) (s : A.X) := (∑ x, f x * A.char s x) / A.vol
def sign (f : Func A) : Func A := fun x => 1 - 2*f x
def mass (x : ℝ) : ℝ := -x * Real.log x
def entropy (f : Func A) := ∑ s, mass ((hat f s)^2)
def spectral (f : Func A) := entropy (sign f)
def loss (f : Func A) (i : A.I) :=
  spectral f - (spectral (restrict f i false) + spectral (restrict f i true))/2

theorem avg_const (A : Cube) (c : ℝ) : avg (A:=A) (fun _ => c) = c := by
  rw [avg,sum_const,card_univ,nsmul_eq_mul]
  change A.vol * c / A.vol = c
  exact mul_div_cancel_left₀ _ A.vol_pos.ne'

theorem avg_neg (f : Func A) : avg (neg f) = 1 - avg f := by
  simp only [avg,neg,sum_sub_distrib,sub_div]
  exact congrArg (· - avg f) (avg_const A 1)

theorem avg_mul (f : Func A) (g : Func B) : avg (tensor f g) = avg f * avg g := by
  change (∑ x : A.X × B.X, f x.1 * g x.2) / (A.prod B).vol = _
  rw [Fintype.sum_prod_type,Cube.vol_prod]
  simp only [←mul_sum,←sum_mul,avg,div_mul_div_comm]

theorem bounds {f : Func A} (h : Binary f) : 0 ≤ avg f ∧ avg f ≤ 1 := by
  have lower (x) : 0 ≤ f x := (h x).elim (fun e => e.ge) (fun e => e ▸ zero_le_one)
  have upper (x) : f x ≤ 1 := (h x).elim (fun e => e ▸ zero_le_one) (fun e => e.le)
  refine ⟨div_nonneg (sum_nonneg fun x _ => lower x) A.vol_pos.le,?_⟩
  refine (div_le_div_of_nonneg_right (sum_le_sum fun x _ => upper x) A.vol_pos.le).trans ?_
  exact (avg_const A 1).le

theorem dc (f : Func A) : hat f A.empty = avg f := by simp [hat,avg,A.constant]

theorem cancel (s : A.X) (h : s ≠ A.empty) : ∑ x, A.char s x = 0 := by
  have e := A.orth s A.empty
  rw [ite_eq_right h] at e
  apply Eq.trans _ e
  apply sum_congr rfl
  intro x _
  rw [A.symmetric x A.empty,A.constant,mul_one,A.symmetric]

theorem hat_mul (f : Func A) (g : Func B) (s : A.X) (t : B.X) :
    hat (tensor f g) (s,t) = hat f s * hat g t := by
  change (∑ x : A.X × B.X, f x.1 * g x.2 * (A.char s x.1 * B.char t x.2)) /
    (A.prod B).vol = _
  rw [Fintype.sum_prod_type,Cube.vol_prod,hat,hat,div_mul_div_comm]
  congr 1
  rw [sum_mul]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem bilinear (f g : Func A) :
    ∑ s, hat f s * hat g s = avg (A:=A) (fun x => f x * g x) := by
  have e (s) : hat f s * hat g s =
      (∑ x, ∑ y, f x * g y * (A.char s x * A.char s y)) / (A.vol * A.vol) := by
    rw [hat,hat,div_mul_div_comm,sum_mul]
    congr 1
    apply sum_congr rfl
    intro x _
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  simp_rw [e]
  rw [←sum_div,sum_comm]
  have row (x : A.X) :
      (∑ s, ∑ y, f x * g y * (A.char s x * A.char s y)) = f x * g x * A.vol := by
    rw [sum_comm]
    simp_rw [←mul_sum,A.orth]
    simp [Cube.vol]
  simp_rw [row]
  rw [←sum_mul,avg]
  field_simp [A.vol_pos.ne']

theorem parseval {f : Func A} (h : Binary f) : ∑ s, (hat f s)^2 = avg f := by
  simp_rw [pow_two]
  rw [bilinear]
  apply congrArg avg
  funext x
  rcases h x with e|e <;> simp [e]

@[simp] theorem mass_zero : mass 0 = 0 := by simp [mass]
@[simp] theorem mass_one : mass 1 = 0 := by simp [mass]

theorem mass_mul (x y : ℝ) : mass (x*y) = y*mass x + x*mass y := by
  by_cases hx : x = 0
  · simp [hx]
  by_cases hy : y = 0
  · simp [hy]
  unfold mass
  rw [Real.log_mul hx hy]
  ring

theorem entropy_tensor {f : Func A} {g : Func B} (h : Binary f) (j : Binary g) :
    entropy (tensor f g) = avg g * entropy f + avg f * entropy g := by
  change (∑ p : A.X × B.X, mass ((hat (tensor f g) (p.1,p.2))^2)) = _
  rw [Fintype.sum_prod_type]
  simp_rw [hat_mul,mul_pow,mass_mul,sum_add_distrib]
  simp only [←sum_mul,←mul_sum,parseval h,parseval j,entropy]

end
end ReadOnce
