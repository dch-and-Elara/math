import Article.Cone

namespace PhasePowers
open Finset
open scoped Classical BigOperators ComplexConjugate Topology
noncomputable section
set_option maxHeartbeats 1300000
variable {I J : Type} {q : ℕ} {z w b : ℂ} {ε δ : ℝ}

variable [Fintype I] {o : I} {H K : Mat I} {R S : Finset I} {i h : I} {m : ℕ}

variable {X Y : Vel I} {j l : I}

open Filter

theorem through (a : 2≤q) (n : Fintype.card I=2*q) (s : Seed q 2 o K) :
    ∀ᶠ H in 𝓝 K, Solution q o H → H=K ∨ ∃ R S,Admissible q o K R S ∧ H∈Orbit K R S := by
  have p : 0<q := by omega
  have u : ∀ᶠ H in 𝓝 K,∀ A∈seeds q o,H=A → A=K := by
    apply (eventually_all_finite (finite_seeds p o)).mpr
    intro A _
    by_cases d : A=K
    · exact Eventually.of_forall (fun _ _ => d)
    filter_upwards [isClosed_singleton.isOpen_compl.mem_nhds
        (show K∉({A} : Set (Mat I)) from Ne.symm d)] with H k b
    exact (k b).elim
  have v : ∀ᶠ H in 𝓝 K,∀ m∈marks q o,H∈family m → K∈family m := by
    apply (eventually_all_finite (finite_marks p o)).mpr
    intro m _
    by_cases d : K∈family m
    · exact Eventually.of_forall (fun _ _ => d)
    have z : IsClosed (family m) := (compact_orbit _ _ _).isClosed
    filter_upwards [z.isOpen_compl.mem_nhds d] with H k b
    exact (k b).elim
  filter_upwards [u,v] with H g r t
  rcases (classification a n).mp t with b|⟨A,R,S,b,m,y⟩
  · exact Or.inl (g _ b rfl)
  have h : K∈Orbit A R S := r (A,R,S) ⟨b,m⟩ y
  refine Or.inr ⟨R,S,?_,by rwa [Orbit.same h]⟩
  obtain ⟨z,t,rfl⟩ := h
  exact b.shift m p ((b.point p n m t).mp s)

def probe (K H : Mat I) : Vel I := fun i j => (H i j/K i j).im

omit [Fintype I] in
theorem probe_step (a : Cells K) (i j) : probe K (step K X) i j=Real.sin (X i j) := by
  rw [probe,step,mul_div_cancel_left₀ _ (a i j).nz,phase,mul_comm,Complex.exp_mul_I]
  simp [Complex.sin_ofReal_re]

theorem scaled_probe (a : 2≤q) (n : Fintype.card I=2*q) (s : Seed q 2 o K) :
    ∀ᶠ H in 𝓝 K,Solution q o H → ∀ r : ℝ,r • probe K H∈cone q o K := by
  filter_upwards [through a n s] with H k t r
  rcases k t with rfl|⟨R,S,m,z,u,rfl⟩
  · left;ext i j;simp [probe,fun i j => (s.torus.on i j).nz]
  right
  refine ⟨R,S,m,Submodule.mem_span_singleton.mpr ⟨r*z.im,?_⟩⟩
  ext i j
  by_cases b : i∈R ∧ j∈S <;>
    simp [probe,mask,twist,b,(s.torus.on i j).nz]

theorem probe_le (a : Cells K) (H L : Mat I) :
    ‖probe K H-probe K L‖ ≤ ‖H-L‖ := by
  simp only [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  intro i j
  have h := Complex.abs_im_le_norm (H i j / K i j-L i j/K i j)
  rw [(a i j).cancel,Complex.sub_im] at h
  exact h.trans ((norm_le_pi_norm (H i-L i) j).trans (norm_le_pi_norm (H-L) i))

omit [Fintype I] in
theorem probe_limit (a : Cells K) (X : Vel I) :
    Tendsto (fun t : ℝ => t⁻¹ • probe K (curve K X t)) (𝓝[>] 0) (𝓝 X) := by
  refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
  have e : HasDerivAt (fun r : ℝ => Real.sin (r*X i j)) (X i j) 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).mul_const (X i j)).sin
  simpa only [curve,Pi.smul_apply,probe_step a,zero_add,zero_mul,Real.sin_zero,
    sub_zero,smul_eq_mul] using e.tendsto_slope_zero_right

end
end PhasePowers
