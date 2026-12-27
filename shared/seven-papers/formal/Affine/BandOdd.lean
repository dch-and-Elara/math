import Affine.BandProfile
open Finset Matrix
open scoped BigOperators
namespace Affine.FiniteAlphabet.High
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

variable {p m : ℕ} [Fact p.Prime]

variable {K : Type*} [Fintype K] [Field K]

def delta (a ν α : ℝ) :=
  let v := a*(1-a)
  let w := ν-a^4
  2*((1-2*(2:ℝ)^α+(3:ℝ)^α)*((1-2*a)^2*w-4*v^3) +
    ((2:ℝ)^α-(3:ℝ)^α)*(w-v^2))

lemma odd_difference (b : K → ℝ) (a ν α : ℝ) (h : (2:K) ≠ 0) (c : K)
    (hs : ∀ x, b (c-x) = b x) (hb : BoolValued b)
    (ha : (𝔼 x, b x) = a) (hν : (𝔼 x, (overlap b x)^2) = ν) :
    degreeMoment α (majority b ∘ affineMap (oddMatrix K) 0) -
      degreeMoment α (majority b) = delta a ν α := by
  let f := majority b
  let e := affineBijection (oddMatrix K) 0 (odd_det h)
  let g := f ∘ e
  have hi (S : Finset (Fin 3)) (hm : (0 ∈ S ↔ 1 ∈ S)) :
      energy S g = energy S f := by
    apply invariant e
    intro x y
    change affineMap _ _ _ = splice _ (affineMap _ _ _) (affineMap _ _ _)
    rw [odd_action,odd_action,odd_action]
    funext i
    fin_cases i <;> by_cases h1 : 1 ∈ S <;> by_cases h2 : 2 ∈ S <;>
      simp [splice,hm,h1,h2]
  have ho := original b a hb ha
  have ht := transformed b a ν h c hs hb ha hν
  let r := shape a a a 0 a a (1-2*a)
  let s := shape (a^2) ν a 0 1 (2*a) (-2)
  have hf : (energy {0} f,energy {0,2} f) = r := (first_energy f).symm.trans ho.1
  have hf' : (energy {1} f,energy {1,2} f) = r := (second_energy f).symm.trans ho.2
  have hg : (energy {0} g,energy {0,2} g) = s := (first_energy g).symm.trans ht.1
  have hg' : (energy {1} g,energy {1,2} g) = s := (second_energy g).symm.trans ht.2
  have pr {x y : ℝ} {a : ℝ × ℝ} (hp : (x,y) = a) : x = a.1 ∧ y = a.2 :=
    ⟨congrArg Prod.fst hp, congrArg Prod.snd hp⟩
  replace hf := pr hf
  replace hf' := pr hf'
  replace hg := pr hg
  replace hg' := pr hg'
  change degreeMoment α g - degreeMoment α f = _
  rw [grouped f g (2*(s.1-r.1)) (2*(s.2-r.2)) α (hi _ (by decide))
    (hi _ (by decide)) (by rw [hi {2} (by decide),hf.1,hf'.1,hg.1,hg'.1]; ring)
    (by rw [hi {0,1} (by decide),hf.2,hf'.2,hg.2,hg'.2]; ring)]
  dsimp [s,r,shape,quad,delta]
  ring

lemma fifth_formula (x : ℝ) (hx : 0 < x) :
    delta (x/(2*x+1)) ((2*x^3+x)/(3*(2*x+1)^3)) 5 =
      -(2*x*(x+1)*(118*x^2+118*x+31))/(3*(2*x+1)^4) := by
  unfold delta
  norm_num [show (5:ℝ) = ((5:ℕ):ℝ) by norm_num, Real.rpow_natCast]
  field_simp
  ring

lemma odd_prime_difference (h : p = 2*m+1) (α : ℝ) :
    degreeMoment α (majority (cut m) ∘ affineMap (oddMatrix (ZMod p)) 0) -
      degreeMoment α (majority (cut m : ZMod p → ℝ)) =
        delta ((m:ℝ)/p) ((2*(m:ℝ)^3+m)/(3*p^3)) α := by
  have h2 : (2:ZMod p) ≠ 0 := by
    have hh := (Fact.out : p.Prime).two_le
    have hv := ZMod.val_natCast_of_lt (by omega : 2 < p)
    norm_num at hv
    intro he
    simp [he] at hv
  have hb : BoolValued (cut m : ZMod p → ℝ) := by intro x; unfold cut; split <;> simp
  exact odd_difference _ _ _ _ h2 _ (reflect_cut h) hb (cut_mean (by omega)) (triangle_square h)

theorem odd_prime_fifth (h : p = 2*m+1) :
    degreeMoment 5 (majority (cut m) ∘ affineMap (oddMatrix (ZMod p)) 0) <
      degreeMoment 5 (majority (cut m : ZMod p → ℝ)) := by
  have hm : 0 < m := by have := (Fact.out : p.Prime).two_le; omega
  have he : (p:ℝ) = 2*m+1 := by exact_mod_cast h
  apply sub_neg.mp
  rw [odd_prime_difference h,he,fifth_formula _ (by exact_mod_cast hm)]
  exact div_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) (by positivity)

lemma third_if (h : p = 2*m+1) (hm : m = 1) :
    degreeMoment 3 (majority (cut m) ∘ affineMap (oddMatrix (ZMod p)) 0) <
      degreeMoment 3 (majority (cut m : ZMod p → ℝ)) := by
  apply sub_neg.mp
  rw [odd_prime_difference h]
  norm_num [delta,h,hm,Real.rpow_natCast]

theorem ternary_third (hp : p = 3) :
    degreeMoment 3 (majority (cut 1) ∘ affineMap (oddMatrix (ZMod p)) 0) <
      degreeMoment 3 (majority (cut 1 : ZMod p → ℝ)) :=
  third_if (p:=p) (m:=1) hp rfl

#print axioms odd_prime_fifth
#print axioms ternary_third
end
end Affine.FiniteAlphabet.High
