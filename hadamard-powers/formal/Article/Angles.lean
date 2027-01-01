import Article.Unit

namespace PhasePowers
open Finset
open scoped Classical BigOperators ComplexConjugate Topology
noncomputable section
set_option maxHeartbeats 1300000
variable {I J : Type} {q : ℕ} {z w b : ℂ} {ε δ : ℝ}

open Real
def phase (x : ℝ) := Complex.exp (Complex.I*x)

@[simp] theorem phase_zero : phase 0=1 := by simp [phase]

theorem on_phase (x) : On (phase x) := by
  rw [phase,mul_comm];exact Complex.norm_exp_ofReal_mul_I _

theorem phase_pow (x) (k : ℕ) : phase x^k=phase (k*x) := by
  unfold phase;rw [←Complex.exp_natCast_mul];congr 1;push_cast;ring

theorem On.arg (a : On z) : phase z.arg=z := by
  simpa [phase,mul_comm Complex.I,a.norm] using Complex.norm_mul_exp_arg_mul_I z

theorem chord (x : ℝ) : ‖phase x-1‖≤|x| := norm_exp_I_mul_ofReal_sub_one_le

theorem arc (a : On z) : 2*|z.arg| ≤ Real.pi * ‖z-1‖ := by
  have d := Complex.abs_arg_le_pi z
  have t : |z.arg/2| ≤ Real.pi/2 := by rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)];linarith
  have h := Real.mul_le_sin (abs_nonneg _) t
  have j : ‖z-1‖ = 2*Real.sin |z.arg/2| := by
    calc
      ‖z-1‖ = ‖phase z.arg-1‖ := congrArg (fun x => ‖x-1‖) a.arg.symm
      _ = _ := by
        rw [phase,Complex.norm_exp_I_mul_ofReal_sub_one,Real.norm_eq_abs,abs_mul,abs_of_pos
          (by norm_num : (0:ℝ)<2),Real.abs_sin_eq_sin_abs_of_abs_le_pi (by linarith [Real.pi_pos])]
  rw [j]
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)] at h ⊢
  field_simp at h
  linarith

theorem short_root (a : 0<q) (u : On z) :
    ∃ x : ℂ, On x ∧ x^q=z ∧ q*‖x-1‖ ≤ 2*‖z-1‖ := by
  have g : (0:ℝ)<q := by positivity
  refine ⟨phase (z.arg/q),on_phase _,?_,?_⟩
  · rw [phase_pow,mul_div_cancel₀ _ g.ne',u.arg]
  refine (mul_le_mul_of_nonneg_left (chord _) g.le).trans ?_
  rw [abs_div,abs_of_pos g,mul_div_cancel₀ _ g.ne']
  linarith [arc u,mul_le_mul_of_nonneg_right Real.pi_le_four (norm_nonneg (z-1))]

theorem nearest (a : 0<q) (u : On z) (h : On b) :
    ∃ w : ℂ, w^q=b ∧ q*‖z-w‖ ≤ 2*‖z^q-b‖ := by
  obtain ⟨x,t,d,r⟩ := short_root a ((u.pow q).div h)
  refine ⟨z/x,by rw [div_pow,d,div_div_cancel₀ (u.pow _).nz],?_⟩
  rw [h.div_one] at r
  have k : ‖z-z/x‖=‖x-1‖ := by
    rw [show z-z/x=z*((x-1)/x) by field_simp [t.nz],u.scale,t.quotient]
  rwa [k]

theorem root_unit (a : 0<q) (h : On b) (p : z^q=b) : On z := by
  have m := congrArg (fun i : ℂ => ‖i‖) p
  simp only [norm_pow,h.norm] at m
  exact (pow_left_inj₀ (norm_nonneg _) zero_le_one a.ne').mp (by simpa)

theorem spacing (a : 0<q) (u : On z) (h : On w) (p : z^q=w^q) (k : z≠w) :
    4 ≤ q*‖z-w‖ := by
  have c := u.div h
  have v : phase (q*(z/w).arg) = 1 := by
    rw [←phase_pow,c.arg,div_pow,p,div_self (h.pow _).nz]
  obtain ⟨n,r⟩ := Complex.exp_eq_one_iff.mp v
  have j : (q:ℝ)*(z/w).arg = n*(2*Real.pi) := by
    simpa using congrArg Complex.im r
  have t : n≠0 := by
    intro m
    rw [m,Int.cast_zero,zero_mul] at j
    have d := (mul_eq_zero.mp j).resolve_left (by positivity)
    have l := c.arg
    rw [d,phase_zero] at l
    exact k ((div_eq_one_iff_eq h.nz).mp l.symm)
  have y : 1 ≤ |(n:ℝ)| := by exact_mod_cast (show (1:ℤ)≤|n| by rw [abs_eq_max_neg];omega)
  have z1 := congrArg abs j
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _),abs_mul,abs_of_pos (by positivity : 0<2*Real.pi)] at z1
  have g := arc c
  rw [h.div_one] at g
  apply le_of_mul_le_mul_left _ Real.pi_pos
  linarith [mul_le_mul_of_nonneg_left g (Nat.cast_nonneg (α:=ℝ) q),
    mul_le_mul_of_nonneg_right y (show 0≤2*Real.pi by positivity)]

end
end PhasePowers
