import Affine.BandMasks
import Affine.BandInterval
open Finset Matrix
open scoped BigOperators
namespace Affine.FiniteAlphabet.High
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

variable {p m : ℕ} [Fact p.Prime]

section
variable {K : Type*} [Fintype K] [Nonempty K]

def vote (u v w : ℝ) := u*v + (u+v-2*(u*v))*w
def majority (b : K → ℝ) (x : Fin 3 → K) := vote (b (x 0)) (b (x 1)) (b (x 2))

lemma vote_bit (b : K → ℝ) (h : BoolValued b) : BoolValued (majority b) := by
  intro x
  rcases h (x 0) with hx|hx <;> rcases h (x 1) with hy|hy <;>
    rcases h (x 2) with hz|hz <;> norm_num [majority,vote,hx,hy,hz]

def quad (μ ν c d : ℝ) := c^2 + 2*c*d*μ + d^2*ν

lemma avg_square (q : K → ℝ) (c d μ ν : ℝ)
    (h : (𝔼 x, q x) = μ) (h' : (𝔼 x, (q x)^2) = ν) :
    (𝔼 x, (c+d*q x)^2) = quad μ ν c d := by
  have he (x : K) : (c+d*q x)^2 = c^2+2*c*d*q x+d^2*(q x)^2 := by ring
  simp [he,expect_add_distrib,← mul_expect,h,h',quad]

def shape (μ ν a c d s t : ℝ) : ℝ × ℝ :=
  let e := quad μ ν (c+s*a) (d+t*a)
  (e,e+(a-a^2)*quad μ ν s t)

lemma profile_eval (H : K → K → ℝ) (b q : K → ℝ) (μ ν a c d s t : ℝ)
    (hb : BoolValued b) (ha : (𝔼 x, b x) = a)
    (h : (𝔼 x, q x) = μ) (h' : (𝔼 x, (q x)^2) = ν)
    (he : ∀ x z, H x z = (c+d*q x)+(s+t*q x)*b z) :
    profile H = shape μ ν a c d s t := by
  have ha' : (𝔼 x, (b x)^2) = a := by
    have hv (x : K) : (b x)^2 = b x := by rcases hb x with hx|hx <;> simp [hx]
    simp_rw [hv,ha]
  have hm (x : K) : (𝔼 z, H x z) = (c+s*a)+(d+t*a)*q x := by
    simp [he,expect_add_distrib,← mul_expect,ha]
    ring
  have hn (x : K) : (𝔼 z, (H x z)^2) =
      ((c+s*a)+(d+t*a)*q x)^2 + (a-a^2)*(s+t*q x)^2 := by
    simp_rw [he]
    rw [avg_square _ _ _ _ _ ha ha',quad]
    ring
  simp only [profile,hm,hn,expect_add_distrib,← mul_expect,avg_square q _ _ μ ν h h',shape]

lemma original (b : K → ℝ) (a : ℝ) (hb : BoolValued b) (ha : (𝔼 x, b x) = a) :
    profile (first (majority b)) = shape a a a 0 a a (1-2*a) ∧
    profile (second (majority b)) = shape a a a 0 a a (1-2*a) := by
  have he : (𝔼 x, (b x)^2) = a := by
    have hv (x : K) : (b x)^2 = b x := by rcases hb x with hx|hx <;> simp [hx]
    simp_rw [hv,ha]
  constructor
  all_goals
    apply profile_eval _ b b _ _ _ _ _ _ _ hb ha ha he
    intro x z
    simp only [first,second,majority,vote,tripleVec_zero,tripleVec_one,tripleVec_two,
      expect_add_distrib,expect_sub_distrib,← expect_mul,← mul_expect,ha,Fintype.expect_const]
    ring

end
variable {K : Type*} [Fintype K] [Field K]

def oddMatrix (K : Type*) [Field K] : Matrix (Fin 3) (Fin 3) K :=
  !![1,1,0;1,-1,0;0,0,1]

lemma odd_det (h : (2:K) ≠ 0) : IsUnit (oddMatrix K).det := by
  have he : (oddMatrix K).det = -2 := by
    rw [Matrix.det_fin_three]
    simp [oddMatrix]
    ring
  exact isUnit_iff_ne_zero.mpr (by rw [he]; exact neg_ne_zero.mpr h)

lemma odd_action (x : Fin 3 → K) :
    affineMap (oddMatrix K) 0 x = tripleVec (x 0+x 1) (x 0-x 1) (x 2) := by
  funext i
  fin_cases i <;> simp [affineMap,oddMatrix,dotProduct,Fin.sum_univ_succ,sub_eq_add_neg]

lemma ov_mean (b : K → ℝ) (a : ℝ) (ha : (𝔼 x, b x) = a) :
    (𝔼 t, overlap b t) = a^2 := by
  have he (x : K) : (𝔼 t, b (x+t)) = a :=
    (Fintype.expect_equiv (Equiv.addLeft x) _ b (fun _ => rfl)).trans ha
  unfold overlap
  rw [expect_comm]
  simp_rw [← mul_expect,he,← expect_mul,ha,sq]

lemma mixed_profile (b : K → ℝ) (a ν : ℝ)
    (hb : BoolValued b) (ha : (𝔼 x, b x) = a)
    (hν : (𝔼 x, (overlap b x)^2) = ν)
    (H : K → K → ℝ) (e : Equiv.Perm K) (X Y : K → Equiv.Perm K)
    (hs : ∀ x z, H x z = 𝔼 y, vote (b (X x y)) (b (Y x y)) (b z))
    (hq : ∀ x, (𝔼 y, b (X x y)*b (Y x y)) = overlap b (e x)) :
    profile H = shape (a^2) ν a 0 1 (2*a) (-2) := by
  have hm := (Fintype.expect_equiv e (fun x => overlap b (e x)) (overlap b) (fun _ => rfl)).trans
    (ov_mean b a ha)
  have hn := (Fintype.expect_equiv e (fun x => (overlap b (e x))^2)
    (fun x => (overlap b x)^2) (fun _ => rfl)).trans hν
  have hu (E : Equiv.Perm K) : (𝔼 y, b (E y)) = a :=
    (Fintype.expect_equiv E _ b (fun _ => rfl)).trans ha
  apply profile_eval _ b _ _ _ _ _ _ _ _ hb ha hm hn
  intro x z
  rw [hs]
  simp only [vote,expect_add_distrib,expect_sub_distrib,← expect_mul,← mul_expect,hq,hu]
  ring

lemma transformed (b : K → ℝ) (a ν : ℝ) (h : (2:K) ≠ 0) (c : K)
    (hs : ∀ x, b (c-x) = b x)
    (hb : BoolValued b) (ha : (𝔼 x, b x) = a) (hν : (𝔼 x, (overlap b x)^2) = ν) :
    let g := majority b ∘ affineMap (oddMatrix K) 0
    profile (first g) = shape (a^2) ν a 0 1 (2*a) (-2) ∧
    profile (second g) = shape (a^2) ν a 0 1 (2*a) (-2) := by
  let E := Equiv.mulLeft₀ (2:K) h
  constructor
  · apply mixed_profile b a ν hb ha hν _ (E.trans (Equiv.subLeft c))
      (fun x => Equiv.addLeft x) (fun x => Equiv.subLeft x)
    · intro x z; simp [first,majority,odd_action]
    intro x
    apply Fintype.expect_equiv (Equiv.addLeft x)
    intro y
    change b (x+y)*b (x-y) = b (x+y)*b (x+y+(c-2*x))
    rw [show x+y+(c-2*x) = c-(x-y) by ring,hs]
  · apply mixed_profile b a ν hb ha hν _ E
      (fun y => Equiv.addRight y) (fun y => Equiv.subRight y)
    · intro y z; simp [second,majority,odd_action]
    intro y
    apply Fintype.expect_equiv (Equiv.subRight y)
    intro x
    change b (x+y)*b (x-y) = b (x-y)*b (x-y+2*y)
    rw [show x-y+2*y = x+y by ring,mul_comm]

#print axioms transformed
end
end Affine.FiniteAlphabet.High
