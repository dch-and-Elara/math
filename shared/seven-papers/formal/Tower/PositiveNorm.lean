import Tower.Valued
namespace Seven.Tower.SignAction
open Seven.Descent.FirstPair NumberField
noncomputable section

lemma sums_mod_three (a b c : ℤ) (h : a^2+b^2 = 3*c) : 3 ∣ a ∧ 3 ∣ b := by
  have e : (a:ZMod 3)^2+(b:ZMod 3)^2 = 0 := by
    have f := congrArg (fun x : ℤ => (x:ZMod 3)) h
    simpa [show (3:ZMod 3) = 0 by decide] using f
  have vanish : ∀ x y : ZMod 3, x^2+y^2=0 → x = 0 ∧ y = 0 := by decide
  have eq := vanish _ _ e
  simpa only [ZMod.intCast_zmod_eq_zero_iff_dvd,Nat.cast_ofNat] using eq

lemma integer_descent (b : ℕ) (a c : ℤ) (h : a^2+(b:ℤ)^2 = 3*c^2) : b = 0 := by
  induction b using Nat.strong_induction_on generalizing a c with
  | ind b ih =>
    by_contra hb
    obtain ⟨⟨u,hu⟩,hd⟩ := sums_mod_three a b _ h
    have hd' : 3 ∣ b := by exact_mod_cast hd
    obtain ⟨v,hv⟩ := hd'
    have hv' : (b:ℤ) = 3*v := by exact_mod_cast hv
    rw [hu,hv'] at h
    have e : c^2+0^2 = 3*(u^2+(v:ℤ)^2) := by nlinarith only [h]
    obtain ⟨w,hw⟩ := (sums_mod_three _ _ _ e).1
    rw [hw] at h
    have eq := ih v (by omega) u w (by nlinarith only [h])
    omega

lemma rational_descent (x y : ℚ) (h : x^2+1=3*y^2) : False := by
  let b := x.den*y.den
  let a : ℤ := x.num*y.den
  let c : ℤ := y.num*x.den
  have pos : 0 < b := Nat.mul_pos x.den_pos y.den_pos
  have eq : (a:ℚ)^2+(b:ℚ)^2 = 3*(c:ℚ)^2 := by
    unfold a b c
    push_cast
    have hx := Rat.num_div_den x
    have hy := Rat.num_div_den y
    have ex := (div_eq_iff (by exact_mod_cast x.den_ne_zero : (x.den:ℚ) ≠ 0)).mp hx
    have ey := (div_eq_iff (by exact_mod_cast y.den_ne_zero : (y.den:ℚ) ≠ 0)).mp hy
    rw [ex,ey]
    linear_combination (x.den:ℚ)^2*(y.den:ℚ)^2*h
  exact pos.ne' (integer_descent b a c (by exact_mod_cast eq))

theorem positive_norm (a : 𝓞 K) (p : ℕ) (hp : 0 < p)
    (abs : (Algebra.norm ℤ a).natAbs = p^2) :
    Algebra.norm ℚ a.val = (p:ℚ)^2 := by
  have h : |Algebra.norm ℤ a| = ((p:ℤ)^2) := by
    rw [← Int.natCast_natAbs,abs]; push_cast; rfl
  rcases eq_or_eq_neg_of_abs_eq (show |Algebra.norm ℤ a| = |(p:ℤ)^2| by
    rw [h,abs_of_nonneg (sq_nonneg _)]) with e|e
  · rw [← Algebra.coe_norm_int,e]; norm_cast
  · have hn : Algebra.norm ℚ a.val = -(p:ℚ)^2 := by rw [← Algebra.coe_norm_int,e]; norm_cast
    rw [norm_formula,QuadraticAlgebra.norm_def] at hn
    let r := a.val.norm
    apply (rational_descent (r.re/p) (r.im/p) _).elim
    have hq : (p:ℚ) ≠ 0 := by positivity
    field_simp
    unfold r
    linear_combination hn

#print axioms positive_norm
end
end Seven.Tower.SignAction
