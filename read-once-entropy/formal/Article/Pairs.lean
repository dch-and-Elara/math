import Article.Split
import Article.Correction

namespace ReadOnce.Cut
open Finset
noncomputable section
set_option maxHeartbeats 870000
variable {A B : Cube} {i : A.I} (p : Cut A i B)

theorem split_sum (w : A.X → ℝ) :
    ∑ x, w x = (∑ s, w (p.iso (false,s))) + ∑ s, w (p.iso (true,s)) := by
  rw [←Equiv.sum_comp p.iso w,Fintype.sum_prod_type,Fintype.sum_bool,add_comm]

include p in
theorem volume : A.vol = 2 * B.vol := by
  unfold Cube.vol
  rw [←Fintype.card_congr p.iso,Fintype.card_prod,Fintype.card_bool,Nat.cast_mul,Nat.cast_ofNat]

theorem coefficient (f : Func A) (a : Bool) (s : B.X) :
    hat f (p.iso (a,s)) = (hat (p.slice f false) s + symbol a true * hat (p.slice f true) s)/2 := by
  rw [hat,p.split_sum,p.volume]
  simp only [p.walsh,hat,slice]
  have u : symbol a false = 1 := by cases a <;> rfl
  simp only [u,one_mul]
  have m (x : B.X) : f (p.iso (true,x)) * (symbol a true * B.char s x) =
      symbol a true * (f (p.iso (true,x)) * B.char s x) := by ring
  simp_rw [m,←mul_sum]
  ring

theorem frozen (f : Func A) (a b : Bool) :
    p.slice (restrict f i b) a = p.slice f b := by
  funext x
  rw [slice,restrict,p.set,slice]

theorem restricted_spectrum (f : Func A) (b : Bool) :
    spectral (restrict f i b) = spectral (p.slice f b) := by
  have eq (c) : p.slice (sign (restrict f i b)) c = sign (p.slice f b) := by
    change sign (p.slice (restrict f i b) c) = _
    rw [p.frozen]
  unfold spectral entropy
  rw [p.split_sum]
  have lo (s : B.X) : hat (sign (restrict f i b)) (p.iso (false,s)) =
      hat (sign (p.slice f b)) s := by
    rw [p.coefficient,eq,eq,show symbol false true = 1 by rfl];ring
  have hi (s : B.X) : hat (sign (restrict f i b)) (p.iso (true,s)) = 0 := by
    rw [p.coefficient,eq,eq,show symbol true true = -1 by rfl];ring
  simp only [lo,hi,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,
    mass_zero,sum_const_zero,add_zero]

theorem two_coefficients (f : Func A) (s : B.X) :
    hat (p.slice f false) s = hat f (p.iso (false,s)) + hat f (p.iso (true,s)) ∧
    hat (p.slice f true) s = hat f (p.iso (false,s)) - hat f (p.iso (true,s)) := by
  rw [p.coefficient,p.coefficient,show symbol false true = 1 by rfl,
    show symbol true true = -1 by rfl]
  constructor <;> ring

theorem pairs (f : Func A) :
    loss f i = ∑ s, phi (hat (sign f) (p.iso (false,s))) (hat (sign f) (p.iso (true,s))) := by
  rw [loss,p.restricted_spectrum,p.restricted_spectrum]
  unfold spectral entropy
  rw [p.split_sum,←sum_add_distrib,←sum_add_distrib,sum_div,←sum_sub_distrib]
  apply sum_congr rfl
  intro s _
  change _ - (mass ((hat (p.slice (sign f) false) s)^2) + mass ((hat (p.slice (sign f) true) s)^2))/2 = _
  rw [(p.two_coefficients _ _).1,(p.two_coefficients _ _).2];rfl

theorem frozen_mean (f : Func A) (b : Bool) : avg (restrict f i b) = avg (p.slice f b) := by
  rw [←ReadOnce.dc,←p.dc,p.coefficient,p.frozen,p.frozen,show symbol false true = 1 by rfl,ReadOnce.dc]
  ring

theorem singleton {f : Func A} (h : Read f) : |hat (sign f) (p.iso (true,B.empty))| = inf f i := by
  have e := (true_means h i).2
  rw [p.frozen_mean,p.frozen_mean,abs_sub_comm] at e
  have avg_sign (g : Func B) : hat (sign g) B.empty = 1-2*avg g := by
    rw [hat_sign,ReadOnce.dc,ite_eq_left rfl]
  rw [p.coefficient,show symbol true true = -1 by rfl]
  change |(hat (sign (p.slice f false)) _ + -1 * hat (sign (p.slice f true)) _)/2| = _
  rw [avg_sign,avg_sign,←e]
  congr 1
  ring
end
end ReadOnce.Cut
