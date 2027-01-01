import Article.Frobenius

namespace PhasePowers
open Finset
open scoped Classical BigOperators ComplexConjugate Topology
noncomputable section
set_option maxHeartbeats 1300000
variable {I J : Type} {q : ℕ} {z w b : ℂ} {ε δ : ℝ}

variable [Fintype I] {o : I} {H K : Mat I} {R S : Finset I} {i h : I} {m : ℕ}

variable {X Y : Vel I} {j l : I}

open Filter

theorem column_bound (a : Cells H) (n : 2≤Fintype.card I) (q : ℕ) :
    ‖errors q (tr H)‖ ≤ (Fintype.card I-1:ℝ)*‖errors q H‖ := by
  have p : (2:ℝ)≤Fintype.card I := by exact_mod_cast n
  have z := mul_nonneg (show (0:ℝ)≤Fintype.card I-1 by linarith) (norm_nonneg (errors q H))
  rw [error_le z]
  intro i h y k d b
  have m := off_lower (H:=tr H) (fun i j => a j i) k y
  rw [←off_energy a] at m
  have g := (error_le (norm_nonneg _)).mp (le_refl ‖errors q H‖)
  have r := m.trans (off_upper (norm_nonneg _) g d b)
  apply le_of_sq_le_sq _ z
  change ‖sums (tr H) k i h‖^2 ≤ _
  have u : 0 ≤ ((Fintype.card I:ℝ)-2)*((Fintype.card I:ℝ)-1)*‖errors q H‖^2 :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) (sq_nonneg _)
  linarith

theorem row_bound (a : Cells H) (n : 2≤Fintype.card I) (q : ℕ) :
    residual q H ≤ (Fintype.card I-1:ℝ)*‖errors q H‖ := by
  have p : (2:ℝ)≤Fintype.card I := by exact_mod_cast n
  exact max_le (le_mul_of_one_le_left (norm_nonneg _) (by linarith)) (column_bound a n q)

theorem limit_deriv (t : Solution q o K) (X : Vel I) :
    Tendsto (fun r : ℝ => r⁻¹ • errors q (curve K X r))
      (𝓝[>] 0) (𝓝 (jac q K X)) := by
  have g := (deriv_errors q K X).tendsto_slope_zero_right
  simpa only [curve,zero_add,zero_smul,step_zero,error_zero.mpr t.2,sub_zero] using g

theorem Null.flip (a : Solution q o K) (n : 2≤Fintype.card I) (x : Flat o X)
    (d : Null q K X) : Null q (tr K) (rev X) := by
  have y := (limit_deriv a.flip (rev X)).norm
  have t := (limit_deriv a X).norm.const_mul ((Fintype.card I:ℝ)-1)
  have u := le_of_tendsto_of_tendsto y t (by
    apply Eventually.of_forall
    intro r
    dsimp only
    rw [norm_smul,norm_smul,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (column_bound (a.1.curve x r).on n q) (norm_nonneg _))
  rw [jac_kernel.mpr d,norm_zero,mul_zero,norm_le_zero_iff,jac_kernel] at u
  exact u

def flatSpace (o : I) : Submodule ℝ (Vel I) where
  carrier := {X | Flat o X}
  zero_mem' := by simp [Flat]
  add_mem' := fun {X Y} (a : Flat o X) (b : Flat o Y) => by
    change Flat o (X+Y);simp [Flat,a.1,a.2,b.1,b.2]
  smul_mem' := fun c _ a => Flat.smul a c

def directions (q : ℕ) (o : I) (K : Mat I) : Submodule ℝ (Vel I) :=
  flatSpace o ⊓ LinearMap.ker (linear q K).toLinearMap

theorem in_kernel : X∈directions q o K ↔ Tangent q o K X := tangent_derivative.symm

theorem row_kernel (a : Solution q o K) (n : 2≤Fintype.card I) :
    X∈directions q o K ↔ Flat o X ∧ jac q K X=0 := by
  rw [in_kernel,jac_kernel]
  exact ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,h.2.flip a n h.1⟩⟩

theorem formula (a : Seed q 2 o K) (p : 0<q) (n : Fintype.card I=2*q) :
    Module.finrank ℝ (directions q o K)+1 = count K := by
  have g : directions q o K=LinearMap.range (encode o K) := by
    ext X;rw [in_kernel,encode_range a p n]
  rw [g];exact seed_dimension a p n

theorem orbit_line (a : Seed q 2 o K) (b : Admissible q o K R S) (u : H∈Orbit K R S)
    (r : ℝ) : Solution q o (step H (r • mask R S)) := by
  obtain ⟨z,k,rfl⟩ := u
  rw [rotation,twist_mul];exact a.twisted b (k.mul (on_phase _))

theorem mask_in (a : Seed q 2 o K) (b : Admissible q o K R S) (u : H∈Orbit K R S) :
    mask R S∈directions q o H := by
  have y := orbit_line a b u
  have g : Solution q o H := by simpa using y 0
  exact ⟨mask_flat b.1,along_zero g (mask_flat b.1) y⟩

theorem off_seed (p : 0<q) (n : Fintype.card I=2*q) (a : Seed q 2 o K)
    (b : Admissible q o K R S) (u : On z) (r : z^q≠1) :
    directions q o (twist K R S z)=Submodule.span ℝ {mask R S} := by
  apply le_antisymm
  · intro X h
    obtain ⟨c,d⟩ := nonseed p n (a.twisted b u) (in_kernel.mp h) b.1 (a.pattern _ _ _) r
    exact Submodule.mem_span_singleton.mpr ⟨c,d.symm⟩
  exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (mask_in a b ⟨z,u,rfl⟩))
#print axioms formula
#print axioms off_seed

end
end PhasePowers
