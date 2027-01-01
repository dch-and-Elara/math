import Article.Regular

namespace PhasePowers
open Finset
open scoped Classical BigOperators ComplexConjugate Topology
noncomputable section
set_option maxHeartbeats 1300000
variable {I J : Type} {q : ℕ} {z w b : ℂ} {ε δ : ℝ}

variable [Fintype I] {o : I} {H K : Mat I} {R S : Finset I} {i h : I} {m : ℕ}

variable {X Y : Vel I} {j l : I}

open Filter

def coord (H K : Mat I) : Vel I := fun i j => (K i j / H i j).arg

omit [Fintype I] in
theorem logs (a : Torus o H) (b : Torus o K) : Flat o (coord H K) ∧ step H (coord H K)=K := by
  constructor
  · simp [Flat,coord,a.row,b.row,a.col,b.col]
  ext i j : 2
  rw [step,coord,((b.on i j).div (a.on i j)).arg,mul_div_cancel₀ _ (a.on i j).nz]

omit [Fintype I] in
theorem logs_near (a : Torus o H) : Tendsto (coord H) (𝓝 H) (𝓝 0) := by
  refine tendsto_pi_nhds.mpr (fun i => tendsto_pi_nhds.mpr fun j => ?_)
  have c : Continuous (fun K : Mat I => K i j/H i j) := by fun_prop
  have u := c.tendsto H
  simp only [div_self (a.on i j).nz] at u
  have m := (Complex.continuousAt_arg (x:=1) (by simp)).tendsto.comp u
  rw [Complex.arg_one] at m;exact m

theorem linear_phase (a : Solution q o H) (k : Integrable q o H) :
    ∃ C : ℝ,0<C ∧ ∀ᶠ X in 𝓝 (0:Vel I),Flat o X →
      distance q o (step H X) ≤ C*residual q (step H X) := by
  obtain ⟨P,c,g,i,t⟩ := transverse q o H
  have u := (strict q H).isLittleO.def (show 0<(2*c)⁻¹ by positivity)
  have l : Tendsto (fun X => (X,P X)) (𝓝 0) (𝓝 (0,0)) := by
    have h := (continuous_id.prodMk P.continuous_of_finiteDimensional).tendsto 0
    simpa using h
  refine ⟨2*c,by positivity,?_⟩
  filter_upwards [l.eventually u] with X e x
  have d := t X x
  have y := k _ (i X)
  have r : field q H (P X)=0 := (field_zero a.1 (i X).1).mpr y
  change ‖field q H X-field q H (P X)-linear q H (X-P X)‖ ≤ (2*c)⁻¹*‖X-P X‖ at e
  rw [r,sub_zero,←div_eq_inv_mul,le_div_iff₀ (by positivity)] at e
  have w := norm_sub_norm_le (linear q H (X-P X)) (field q H X)
  rw [norm_sub_rev] at w
  refine ((distance_le y _).trans (step_le a.1.on _ _)).trans ?_
  rw [←norm_field]
  linarith [mul_le_mul_of_nonneg_left w g.le]

theorem local_linear (a : Solution q o H) (k : Integrable q o H) :
    ∃ C : ℝ,0<C ∧ ∀ᶠ K in 𝓝 H,Torus o K → distance q o K ≤ C*residual q K := by
  obtain ⟨C,c,h⟩ := linear_phase a k
  refine ⟨C,c,?_⟩
  filter_upwards [(logs_near a.1).eventually h] with K t b
  have m := t (logs a.1 b).1
  rwa [(logs a.1 b).2] at m

end
end PhasePowers
