import Network.SourceLinearCosts

namespace Network.Source
open Set

variable {s n : ℕ} (G : Topology s n) {d : Fin s → ℕ} {b : Fin n → ℕ}

noncomputable def linearRun (f : Linear G d b) (v : Fin n) :
    Source d →L[ℝ] Block (outputDim G d b v) :=
  (f v).comp ((ContinuousLinearMap.pi fun i : G.raw v => ContinuousLinearMap.proj i.val).prod
    (ContinuousLinearMap.pi fun w : G.incoming v => linearRun f w.val))
termination_by v.val
decreasing_by exact G.earlier v w w.property

theorem linearRun_eq (f : Linear G d b) (x : Source d) (v : Fin n) :
    linearRun G f v x = run G (fun w => f w) x v := by
  rw [linearRun,run_ports]
  change f v ((fun i => x i.val),fun w : G.incoming v => linearRun G f w.val x) =
    f v (ports G v x (run G (fun w => f w) x))
  exact congrArg (f v) (Prod.ext rfl (funext fun w => linearRun_eq f x w.val))
termination_by v.val
decreasing_by exact G.earlier v w w.property

/-- A product source with two distinct allowed scalar values spans every
    source direction by differences of allowed tuples. -/
theorem linear_exact_of_two_points (f : Linear G d b) {K : Set ℝ} {a c : ℝ}
    (ha : a ∈ K) (hc : c ∈ K) (hne : c ≠ a) (h : Exact G K (fun w => f w)) :
    Exact G univ (fun w => f w) := by
  classical
  intro x _ v i hi
  let F : Source d →L[ℝ] Block (outputDim G d b v) := linearRun G f v - wantedLinear G hi
  have hF (y : Source d) (hy : Supported K y) : F y = 0 := by
    change linearRun G f v y - wantedLinear G hi y = 0
    rw [linearRun_eq,sub_eq_zero]
    exact h y hy v i hi
  let z : Source d := fun _ _ => a
  have hz : F z = 0 := hF z (fun _ _ => ha)
  let u (p : Σ j, Fin (d j)) : Source d := fun j k => if (⟨j,k⟩ : Σ j, Fin (d j)) = p then 1 else 0
  have hu (p : Σ j, Fin (d j)) : F (u p) = 0 := by
    let y : Source d := fun j k => if (⟨j,k⟩ : Σ j, Fin (d j)) = p then c else a
    have hy : Supported K y := fun j k => by unfold y; split <;> assumption
    have he : y-z = (c-a) • u p := by
      ext j k
      simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,y,z,u]
      split <;> simp_all
    have he' := congrArg F he
    rw [map_sub,map_smul,hF y hy,hz,sub_self] at he'
    exact (smul_eq_zero.mp he'.symm).resolve_left (sub_ne_zero.mpr hne)
  have hex : x = ∑ p : Σ j, Fin (d j), x p.1 p.2 • u p := by
    ext j k
    rw [Finset.sum_apply,Finset.sum_apply]
    simp [u,Pi.smul_apply,smul_eq_mul,mul_ite]
  have hx : F x = 0 := by
    rw [hex,map_sum]
    simp [hu]
  change linearRun G f v x - wantedLinear G hi x = 0 at hx
  rw [linearRun_eq,sub_eq_zero] at hx
  exact hx

#print axioms Network.Source.linear_exact_of_two_points
end Network.Source
