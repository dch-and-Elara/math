import Affine.BandCharacters
import Affine.BandOdd
open Finset Matrix
open scoped BigOperators
namespace Affine.FiniteAlphabet.High
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

variable {p m : ℕ} [Fact p.Prime]

variable {K : Type*} [Field K] [Fintype K]

def variance (a : ℝ) := a*(1-a)
def spectralWeight (b : K → ℝ) (a : ℝ) (ψ : AddChar K ℂ) :=
  mass (fun x => b x-a) ψ / variance a

def collision (b : K → ℝ) (a : ℝ) := 2 * ∑ ψ, spectralWeight b a ψ ^ 2

lemma weight_sum (b : K → ℝ) (a : ℝ) (hb : BoolValued b) (ha : (𝔼 x, b x) = a)
    (hv : variance a ≠ 0) : ∑ ψ, spectralWeight b a ψ = 1 := by
  have he (x : K) : (b x-a)^2 = (1-2*a)*b x+a^2 := by
    rcases hb x with h|h <;> rw [h] <;> ring
  unfold spectralWeight
  rw [← sum_div,char_parseval,div_eq_iff hv]
  simp only [he,expect_add_distrib,← mul_expect,ha,Fintype.expect_const,variance]
  ring

lemma collision_eq (b : K → ℝ) (a ν : ℝ) (ha : (𝔼 x, b x) = a)
    (hν : (𝔼 x, (overlap b x)^2) = ν) :
    collision b a = 2*((ν-a^4)/(variance a)^2) := by
  have he (t : K) : overlap (fun x => b x-a) t = overlap b t - a^2 := by
    have hm : (𝔼 x, b (x+t)) = a :=
      (Fintype.expect_equiv (Equiv.addRight t) _ b (fun _ => rfl)).trans ha
    simp only [overlap,sub_mul,mul_sub,expect_sub_distrib,← mul_expect,← expect_mul,
      Fintype.expect_const,ha,hm]
    ring
  have hs (t : K) : (overlap b t-a^2)^2 =
      (overlap b t)^2-2*a^2*overlap b t + a^4 := by ring
  simp only [collision,spectralWeight,div_pow,← sum_div,fourth,he,hs,expect_add_distrib,
    expect_sub_distrib,← mul_expect,Fintype.expect_const,ov_mean b a ha,hν]
  ring

theorem cut_collision (h : p = 2*m+1) :
    collision (cut m : ZMod p → ℝ) ((m:ℝ)/p) =
      2/3 + 2/(3*(m:ℝ)*(m+1)) := by
  have hm : 0 < m := by have := (Fact.out : p.Prime).two_le; omega
  have he : (p:ℝ) = 2*m+1 := by exact_mod_cast h
  rw [collision_eq _ _ _ (cut_mean (by omega)) (triangle_square h),variance,he]
  rw [show 1-(m:ℝ)/(2*m+1) = (m+1)/(2*m+1) by field_simp; ring]
  field_simp
  ring

theorem collision_bound (h : p = 2*m+1) :
    2/3 < collision (cut m : ZMod p → ℝ) ((m:ℝ)/p) := by
  have hm : 0 < m := by have := (Fact.out : p.Prime).two_le; omega
  rw [cut_collision h]
  exact lt_add_of_pos_right _ (by positivity)

def originalGap (p a c α : ℝ) :=
  4*(variance a)^3*((c/(p^2-1)-2)*((2:ℝ)^α-1) +
                    (c-2/(p^2-1))*((3:ℝ)^α-(2:ℝ)^α))

lemma gap_identity (p a ν α : ℝ) (hv : variance a ≠ 0) (hp : p^2-1 ≠ 0)
    (he : (1-2*a)^2*(p^2-1) = 4*variance a) :
    -delta a ν α = originalGap p a (2*((ν-a^4)/(variance a)^2)) α := by
  let v := variance a
  let w := ν-a^4
  let c := 2*(w/v^2)
  let u := (1-2*a)^2*w - 4*v^3
  have hc : c*v^2 = 2*w := by
    unfold c
    rw [mul_assoc,div_mul_cancel₀ _ (pow_ne_zero 2 hv)]
  have hb : (1-2*a)^2 = 1-4*v := by unfold v variance; ring
  have h₁ : 2*u = 4*v^3*(c/(p^2-1)-2) := by
    have hh : 4*v^3*(c/(p^2-1)) = (1-2*a)^2*(c*v^2) := by
      rw [← mul_div_assoc,div_eq_iff hp]
      change (1-2*a)^2*(p^2-1) = 4*v at he
      linear_combination -(c*v^2)*he
    rw [mul_sub (4*v^3),hh,hc]
    unfold u
    ring
  have h₂ : 2*(w-v^2-u) = 4*v^3*(c-2/(p^2-1)) := by
    have hh : 4*v^3*(2/(p^2-1)) = (1-2*a)^2*(2*v^2) := by
      rw [← mul_div_assoc,div_eq_iff hp]
      change (1-2*a)^2*(p^2-1) = 4*v at he
      linear_combination -(2*v^2)*he
    rw [mul_sub (4*v^3),hh,hb,show 4*v^3*c = 4*v*(c*v^2) by ring,hc]
    unfold u
    rw [hb]
    ring
  change -(2*((1-2*(2:ℝ)^α+(3:ℝ)^α)*u + ((2:ℝ)^α-(3:ℝ)^α)*(w-v^2))) =
    4*v^3*((c/(p^2-1)-2)*((2:ℝ)^α-1) + (c-2/(p^2-1))*((3:ℝ)^α-(2:ℝ)^α))
  linear_combination ((2:ℝ)^α-1)*h₁ + ((3:ℝ)^α-(2:ℝ)^α)*h₂

/-- D97's original-minus-transformed formula with the actual normalized spectrum. -/
theorem original_difference (h : p = 2*m+1) (α : ℝ) :
    degreeMoment α (majority (cut m : ZMod p → ℝ)) -
      degreeMoment α (majority (cut m) ∘ affineMap (oddMatrix (ZMod p)) 0) =
      originalGap p ((m:ℝ)/p) (collision (cut m : ZMod p → ℝ) ((m:ℝ)/p)) α := by
  have hm : 0 < m := by have := (Fact.out : p.Prime).two_le; omega
  have hp : 1 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have he : (p:ℝ) = 2*m+1 := by exact_mod_cast h
  rw [← neg_sub,odd_prime_difference h,
      collision_eq _ _ _ (cut_mean (by omega)) (triangle_square h)]
  apply gap_identity
  · unfold variance
    have : (m:ℝ)/p < 1 := (div_lt_one (by linarith)).mpr (by exact_mod_cast (by omega : m < p))
    exact mul_ne_zero (by positivity) (sub_ne_zero.mpr this.ne')
  · nlinarith
  · rw [he,variance]
    field_simp
    ring

#print axioms original_difference
#print axioms cut_collision
end
end Affine.FiniteAlphabet.High
