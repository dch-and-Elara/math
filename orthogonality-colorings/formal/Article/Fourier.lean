import Article.Cube
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-! Entry formula for the projections onto the signed Fourier vectors.
Writing down the outer products avoids a choice of square root of n. -/
namespace OrthoColor.Fourier
open Finset
open scoped Matrix ComplexConjugate
noncomputable section
set_option maxHeartbeats 950000
variable {n : ℕ} [NeZero n]

def phase (a i j : Fin n) : ℂ :=
  ZMod.stdAddChar ((ZMod.finEquiv n i - ZMod.finEquiv n j) * ZMod.finEquiv n a)

theorem path (a i j k : Fin n) : phase a i k * phase a k j = phase a i j := by
  rw [phase,phase,phase,←AddChar.map_add_eq_mul,←add_mul,sub_add_sub_cancel]

theorem phase_conj (a i j : Fin n) : star (phase a j i) = phase a i j := by
  have h (t : ZMod n) : star (ZMod.stdAddChar t) = ZMod.stdAddChar (-t) := by
    rw [AddChar.map_neg_eq_inv,ZMod.stdAddChar_apply,←Circle.coe_inv]
    exact (Circle.coe_inv_eq_conj _).symm
  rw [phase,phase,h,←neg_mul,neg_sub]

theorem ortho (i j : Fin n) (h : i ≠ j) : ∑ a, phase a i j = 0 := by
  let r := ZMod.finEquiv n i - ZMod.finEquiv n j
  let f := ZMod.stdAddChar.mulShift r
  have hf : f ≠ 0 := by
    intro e
    have he : ZMod.stdAddChar r = 1 := by
      simpa only [f,AddChar.mulShift_apply,mul_one] using AddChar.eq_zero_iff.mp e (1:ZMod n)
    have hr := ZMod.injective_stdAddChar (he.trans ZMod.stdAddChar.map_zero_eq_one.symm)
    exact h ((ZMod.finEquiv n).injective (sub_eq_zero.mp hr))
  exact (Equiv.sum_comp (ZMod.finEquiv n).toEquiv f).trans (f.sum_eq_zero_iff_ne_zero.mpr hf)

def P (a : Fin n) (x : Vertex n) : Op n :=
  Matrix.of fun i j => ((n:ℂ)⁻¹ * (coord x i:ℂ) * (coord x j:ℂ)) * phase a i j

theorem herm (a : Fin n) (x : Vertex n) : (P a x)ᴴ = P a x := by
  ext i j
  rw [Matrix.conjTranspose_apply,P,Matrix.of_apply,Matrix.of_apply,star_mul,phase_conj]
  simp only [star_mul,Complex.star_def,Complex.conj_ofReal,map_inv₀,map_natCast]
  ring

theorem cover (x : Vertex n) : ∑ a, P a x = 1 := by
  ext i j
  simp only [P,Matrix.sum_apply,Matrix.of_apply,←mul_sum,Matrix.one_apply]
  by_cases e : i = j
  · subst j
    have h : (coord x i:ℂ) * (coord x i:ℂ) = 1 := by exact_mod_cast coord_sq x i
    have ne : (n:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
    rw [mul_assoc _ (coord x i:ℂ) (coord x i:ℂ),h,mul_one]
    simp [phase,ne]
  rw [ortho _ _ e,mul_zero,ite_eq_right e]

theorem product (a : Fin n) (x y : Vertex n) (i j : Fin n) :
    (P a x * P a y) i j =
      ((n:ℂ)⁻¹ ^ 2 * (coord x i:ℂ) * coord y j * phase a i j) *
        ((∑ k, coord x k * coord y k : ℝ):ℂ) := by
  rw [Matrix.mul_apply,Complex.ofReal_sum,Finset.mul_sum]
  apply sum_congr rfl
  intro k _
  rw [P,P,Matrix.of_apply,Matrix.of_apply,Complex.ofReal_mul,←path a i j k]
  ring

theorem idem (a : Fin n) (x : Vertex n) : P a x * P a x = P a x := by
  ext i j
  rw [product]
  simp only [coord_sq,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,
    Complex.ofReal_natCast,P,Matrix.of_apply]
  have ne : (n:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  field_simp

def coloring (n : ℕ) [NeZero n] : Coloring n n n where
  P := P
  herm := herm
  cover := cover
  idem := idem
  edge := by
    intro a x y h
    ext i j
    unfold Adj at h
    rw [product,h,Complex.ofReal_zero,mul_zero,Matrix.zero_apply]

end
end OrthoColor.Fourier
