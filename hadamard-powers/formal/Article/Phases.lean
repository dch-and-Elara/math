import Article.Nonseed

namespace PhasePowers
open Finset
open scoped Classical BigOperators ComplexConjugate Topology
noncomputable section
set_option maxHeartbeats 1300000
variable {I J : Type} {q : ℕ} {z w b : ℂ} {ε δ : ℝ}

variable [Fintype I] {o : I} {H K : Mat I} {R S : Finset I} {i h : I} {m : ℕ}

variable {X Y : Vel I} {j l : I}

def step (H : Mat I) (X : Vel I) : Mat I := fun i j => H i j*phase (X i j)
def curve (H : Mat I) (X : Vel I) (t : ℝ) := step H (t • X)
def field (q : ℕ) (H : Mat I) (X : Vel I) : Out q I × Out q I :=
  (errors q (step H X),errors q (tr (step H X)))
def linear (q : ℕ) (H : Mat I) := fderiv ℝ (field q H) 0

omit [Fintype I] in
@[simp] theorem step_zero (H : Mat I) : step H 0=H := by ext;simp [step]

omit [Fintype I] in
theorem Torus.step (a : Torus o H) (b : Flat o X) : Torus o (PhasePowers.step H X) := by
  refine ⟨fun i j => (a.on i j).mul (on_phase _),fun j => ?_,fun i => ?_⟩
  · simp [PhasePowers.step,b.1,a.row]
  simp [PhasePowers.step,b.2,a.col]

omit [Fintype I] in
theorem Flat.smul (b : Flat o X) (r : ℝ) : Flat o (r • X) := by simp [Flat,b.1,b.2]

omit [Fintype I] in
theorem Torus.curve (a : Torus o H) (b : Flat o X) (r : ℝ) : Torus o (PhasePowers.curve H X r) :=
  a.step (b.smul _)

omit [Fintype I] in
theorem phase_sub (x y : ℝ) : phase (x-y)=phase x/phase y := by
  rw [phase,Complex.ofReal_sub,mul_sub,Complex.exp_sub];rfl

omit [Fintype I] in
theorem phased (H : Mat I) (X : Vel I) (i h j : I) (k : ℕ) :
    quot (step H X i) (step H X h) j^k =
      quot (H i) (H h) j^k * phase ((k:ℝ)*(X i j-X h j)) := by
  simp only [step,quot,mul_div_mul_comm,mul_pow,←phase_sub,phase_pow]

@[fun_prop] theorem smooth_real : ContDiff ℝ 2 Complex.ofReal := Complex.ofRealCLM.contDiff
theorem smooth (q : ℕ) (H : Mat I) : ContDiff ℝ 2 (field q H) := by
  have r (K : Mat I) : ContDiff ℝ 2 (fun X : Vel I => errors q (step K X)) := by
    refine contDiff_pi.mpr fun k => contDiff_pi.mpr fun i => contDiff_pi.mpr fun j => ?_
    by_cases t : 0<k.val ∧ i≠j
    · simp only [errors,ite_eq_left t,sums,phased,phase]
      fun_prop
    simp only [errors,ite_eq_right t];fun_prop
  exact (r H).prodMk ((r (tr H)).comp (show ContDiff ℝ 2 (rev (I:=I)) by unfold rev;fun_prop))

theorem strict (q : ℕ) (H : Mat I) : HasStrictFDerivAt (field q H) (linear q H) 0 :=
  (smooth q H).hasStrictFDerivAt (by norm_num)

theorem norm_field (q : ℕ) (H : Mat I) (X : Vel I) :
    ‖field q H X‖=residual q (step H X) := rfl

theorem field_zero (t : Torus o H) (b : Flat o X) :
    field q H X=0 ↔ Solution q o (step H X) := by
  rw [←residual_zero (t.step b),←norm_field,norm_eq_zero]

theorem step_le (a : Cells H) (X Y : Vel I) :
    ‖step H X-step H Y‖≤‖X-Y‖ := by
  rw [norm_le (norm_nonneg _)]
  intro i j
  simp only [step,←mul_sub,(a i j).scale]
  rw [←(on_phase _).div_one,←phase_sub]
  exact (chord _).trans ((norm_le_pi_norm (X i-Y i) j).trans (norm_le_pi_norm (X-Y) i))

omit [Fintype I] in
theorem rotation (H : Mat I) (R S : Finset I) (t : ℝ) :
    step H (t • mask R S)=twist H R S (phase t) := by
  ext i j : 2
  by_cases k : i∈R ∧ j∈S <;> simp [step,mask,twist,k]

end
end PhasePowers
