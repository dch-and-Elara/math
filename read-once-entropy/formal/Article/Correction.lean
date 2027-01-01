import Article.Influence

namespace ReadOnce
open Finset
noncomputable section
set_option maxHeartbeats 860000
variable {A B : Cube} {f : Func A} {g : Func B}

/-- Phi on actual coefficients, before squaring their absolute values. -/
def phi (x t : ℝ) :=
  mass (x^2) + mass (t^2) - (mass ((x+t)^2) + mass ((x-t)^2))/2

def dcChange (u : ℝ) := mass ((1-2*u)^2) - mass ((2*u)^2)
def rawLoss (f : Func A) (i : A.I) :=
  entropy f - (entropy (restrict f i false) + entropy (restrict f i true))/2
def corrected (f : Func A) (i : A.I) :=
  loss f i - phi (1-2*avg f) (inf f i)

theorem hat_sign (f : Func A) (s : A.X) :
    hat (sign f) s = (if s=A.empty then 1 else 0) - 2*hat f s := by
  simp only [hat,sign,sub_mul,one_mul,mul_assoc,sum_sub_distrib,←mul_sum,sub_div,mul_div_assoc]
  by_cases h : s = A.empty
  · subst s
    have e : ∑ x, A.char A.empty x = A.vol := by simp [A.constant,Cube.vol]
    rw [e,div_self A.vol_pos.ne',ite_eq_left rfl]
  rw [cancel s h,zero_div,ite_eq_right h]

theorem spectral_truth (h : Read f) :
    spectral f = 4 * entropy f + avg f * mass 4 + dcChange (avg f) := by
  have e (s : A.X) : mass ((hat (sign f) s)^2) =
      mass (4*(hat f s)^2) + if s=A.empty then dcChange (avg f) else 0 := by
    rw [hat_sign]
    by_cases he : s = A.empty
    · subst s
      rw [ite_eq_left rfl,ite_eq_left rfl,dc,dcChange,show 4*avg f^2 = (2*avg f)^2 by ring]
      ring
    rw [ite_eq_right he,ite_eq_right he,zero_sub,neg_sq,mul_pow,show (2:ℝ)^2=4 by norm_num,add_zero]
  unfold spectral entropy
  simp_rw [e,mass_mul]
  rw [sum_add_distrib,sum_add_distrib,←sum_mul,←mul_sum,parseval h.binary]
  simp
  ring

theorem spectral_neg (f : Func A) : spectral (neg f) = spectral f := by
  have h (s : A.X) : hat (sign (neg f)) s = -hat (sign f) s := by
    have eq : sign (neg f) = fun x => -sign f x := funext fun x => by unfold sign neg;ring
    rw [eq]
    simp [hat,neg_div]
  unfold spectral entropy
  simp_rw [h,neg_sq]

theorem loss_neg (f : Func A) (i : A.I) : loss (neg f) i = loss f i := by
  simp only [loss,flip_fix,spectral_neg]

theorem change_identity {a b u t : ℝ} (h : a+b = 2*u) (e : |a-b| = t) :
    dcChange u - (dcChange a + dcChange b)/2 = phi (1-2*u) t - phi (2*u) t := by
  have main (v : ℝ) (hv : v = a-b ∨ v = b-a) :
      dcChange u - (dcChange a + dcChange b)/2 = phi (1-2*u) v - phi (2*u) v := by
    unfold dcChange phi
    rcases hv with h1|h2
    · rw [show 1-2*u+v = 1-2*b by linarith,show 1-2*u-v=1-2*a by linarith,
        show 2*u+v=2*a by linarith,show 2*u-v=2*b by linarith]
      ring
    rw [show 1-2*u+v=1-2*a by linarith,show 1-2*u-v=1-2*b by linarith,
      show 2*u+v=2*b by linarith,show 2*u-v=2*a by linarith]
    ring
  apply main
  subst t
  rcases le_total a b with h|h
  · exact .inr (by rw [abs_of_nonpos (sub_nonpos.mpr h),neg_sub])
  exact .inl (abs_of_nonneg (sub_nonneg.mpr h))

theorem corrected_eq (h : Read f) (i : A.I) :
    corrected f i = 4 * rawLoss f i - phi (2*avg f) (inf f i) := by
  obtain ⟨a,b⟩ := true_means h i
  have q := change_identity a b
  rw [corrected,loss,spectral_truth h,spectral_truth (h.fixed _ _),
    spectral_truth (h.fixed _ _),rawLoss]
  linear_combination q - mass 4/2 * a

theorem raw_left (h : Read f) (j : Read g) (i : A.I) :
    rawLoss (tensor f g) (.inl i) = avg g * rawLoss f i := by
  erw [rawLoss,left_fix,left_fix,entropy_tensor h.binary j.binary,
    entropy_tensor (h.fixed _ _).binary j.binary,entropy_tensor (h.fixed _ _).binary j.binary,rawLoss]
  linear_combination -(entropy g/2)*(true_means h i).1

theorem raw_right (h : Read f) (j : Read g) (i : B.I) :
    rawLoss (tensor f g) (.inr i) = avg f * rawLoss g i := by
  erw [rawLoss,right_fix,right_fix,entropy_tensor h.binary j.binary,
    entropy_tensor h.binary (j.fixed _ _).binary,entropy_tensor h.binary (j.fixed _ _).binary,rawLoss]
  linear_combination -(entropy f/2)*(true_means j i).1

end
end ReadOnce
