import Mumford.Certificate
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum

namespace Seven.Descent

structure Bounds where
  lo : ℚ
  hi : ℚ
  deriving DecidableEq, Repr

namespace Bounds

def Contains (I : Bounds) (x : ℝ) : Prop := (I.lo : ℝ) ≤ x ∧ x ≤ (I.hi : ℝ)

def point (a : ℚ) : Bounds := ⟨a,a⟩

def add (I J : Bounds) : Bounds := ⟨I.lo+J.lo,I.hi+J.hi⟩

def mul (I J : Bounds) : Bounds :=
  ⟨min (min (I.lo*J.lo) (I.hi*J.lo)) (min (I.lo*J.hi) (I.hi*J.hi)),
    max (max (I.lo*J.lo) (I.hi*J.lo)) (max (I.lo*J.hi) (I.hi*J.hi))⟩

theorem contains_point (a : ℚ) : (point a).Contains (a : ℝ) := ⟨le_rfl,le_rfl⟩

theorem contains_add {I J : Bounds} {x y : ℝ} (hx : I.Contains x) (hy : J.Contains y) :
    (I.add J).Contains (x+y) := by
  refine ⟨?_,?_⟩
  · simpa [add] using add_le_add hx.1 hy.1
  · simpa [add] using add_le_add hx.2 hy.2

private theorem mul_left_bounds {a x b : ℝ} (h1 : a ≤ x) (h2 : x ≤ b) (c : ℝ) :
    min (a*c) (b*c) ≤ x*c ∧ x*c ≤ max (a*c) (b*c) := by
  by_cases h : 0 ≤ c
  · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_right h1 h),
      (mul_le_mul_of_nonneg_right h2 h).trans (le_max_right _ _)⟩
  · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_right h2 (le_of_not_ge h)),
      (mul_le_mul_of_nonpos_right h1 (le_of_not_ge h)).trans (le_max_left _ _)⟩

theorem contains_mul {I J : Bounds} {x y : ℝ} (hx : I.Contains x) (hy : J.Contains y) :
    (I.mul J).Contains (x*y) := by
  let a := (I.lo : ℝ)
  let b := (I.hi : ℝ)
  let c := (J.lo : ℝ)
  let d := (J.hi : ℝ)
  have hc := mul_left_bounds hx.1 hx.2 c
  have hd := mul_left_bounds hx.1 hx.2 d
  have he := mul_left_bounds hy.1 hy.2 x
  have hlow : min (min (a*c) (b*c)) (min (a*d) (b*d)) ≤ x*y := by
    rw [mul_comm x y]
    exact (le_min ((min_le_left _ _).trans (by simpa [mul_comm] using hc.1))
      ((min_le_right _ _).trans (by simpa [mul_comm] using hd.1))).trans he.1
  have hhigh : x*y ≤ max (max (a*c) (b*c)) (max (a*d) (b*d)) := by
    rw [mul_comm x y]
    have hxc : c*x ≤ max (a*c) (b*c) := by simpa [mul_comm] using hc.2
    have hxd : d*x ≤ max (a*d) (b*d) := by simpa [mul_comm] using hd.2
    exact he.2.trans (max_le (hxc.trans (le_max_left _ _)) (hxd.trans (le_max_right _ _)))
  exact ⟨by simpa [mul, a,b,c,d] using hlow, by simpa [mul, a,b,c,d] using hhigh⟩

def eval (I : Bounds) (p : Seven.Mumford.QPoly) : Bounds :=
  p.foldr (fun a B => (point a).add (I.mul B)) (point 0)

theorem contains_eval {I : Bounds} {x : ℝ} (hx : I.Contains x)
    (p : Seven.Mumford.QPoly) : (I.eval p).Contains (Seven.Mumford.QPoly.eval x p) := by
  induction p with
  | nil => simpa [eval] using contains_point 0
  | cons a p ih =>
    exact contains_add (contains_point a) (contains_mul hx ih)

def sign (I : Bounds) : Option Bool := if 0 < I.lo then some false else
  if I.hi < 0 then some true else none

theorem sign_sound {I : Bounds} {x : ℝ} {b : Bool}
    (hx : I.Contains x) (h : I.sign = some b) : (decide (x < 0)) = b := by
  unfold sign at h
  split at h
  · rename_i hh
    have hp : 0 < x := (by exact_mod_cast hh : (0 : ℝ) < I.lo).trans_le hx.1
    simpa [not_lt.mpr hp.le] using h
  · split at h
    · rename_i hh
      have hn : x < 0 := hx.2.trans_lt (by exact_mod_cast hh)
      simpa [hn] using h
    · contradiction

theorem sign_ne_zero {I : Bounds} {x : ℝ} {b : Bool}
    (hx : I.Contains x) (h : I.sign = some b) : x ≠ 0 := by
  unfold sign at h
  split at h
  · rename_i hh
    exact ((by exact_mod_cast hh : (0 : ℝ) < I.lo).trans_le hx.1).ne'
  · split at h
    · rename_i hh
      exact (hx.2.trans_lt (by exact_mod_cast hh)).ne
    · contradiction

end Bounds
end Seven.Descent

