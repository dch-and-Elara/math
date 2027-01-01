import Article.Phases

namespace PhasePowers
open Finset
open scoped Classical BigOperators ComplexConjugate Topology
noncomputable section
set_option maxHeartbeats 1300000
variable {I J : Type} {q : ℕ} {z w b : ℂ} {ε δ : ℝ}

variable [Fintype I] {o : I} {H K : Mat I} {R S : Finset I} {i h : I} {m : ℕ}

variable {X Y : Vel I} {j l : I}

def jac (q : ℕ) (H : Mat I) (X : Vel I) : Out q I :=
  fun k i h => if 0<k.val ∧ i≠h then Complex.I*k.val*drift H X i h k.val else 0

theorem jac_kernel : jac q H X=0 ↔ Null q H X := by
  constructor
  · intro z i h k n p b
    have y := congrFun (congrFun (congrFun z ⟨n,b⟩) i) h
    rw [jac,ite_eq_left (And.intro p k)] at y
    exact (mul_eq_zero.mp y).resolve_left (mul_ne_zero Complex.I_ne_zero (by positivity))
  intro y
  ext k i j : 3
  rw [jac];split
  next m => rw [y i j m.2 _ m.1 k.isLt,mul_zero];rfl
  rfl

theorem deriv_rot (x : ℝ) :
    HasDerivAt (fun t : ℝ => phase (x*t)) (Complex.I*x) 0 := by
  have k := (((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (0:ℝ)
    ((hasDerivAt_id' (0:ℝ)).const_mul x)).const_mul Complex.I).cexp)
  simpa [phase,Function.comp_def] using k

theorem deriv_row (H : Mat I) (X : Vel I) (i h : I) (k : ℕ) :
    HasDerivAt (fun t : ℝ => sums (curve H X t) k i h) (Complex.I*k*drift H X i h k) 0 := by
  let f (j : I) (t : ℝ) := quot (H i) (H h) j^k * phase ((k*(X i j-X h j))*t)
  have d : (fun t : ℝ => sums (curve H X t) k i h)=fun t => ∑ j,f j t := by
    ext t
    unfold sums curve f
    apply sum_congr rfl;intro j _
    rw [phased]
    simp only [Pi.smul_apply,smul_eq_mul];ring_nf
  rw [d,drift,Finset.mul_sum]
  refine HasDerivAt.fun_sum fun j _ => ?_
  have m := (deriv_rot (k*(X i j-X h j))).const_mul (quot (H i) (H h) j^k)
  convert m using 1
  push_cast;ring

theorem deriv_errors (q : ℕ) (H : Mat I) (X : Vel I) :
    HasDerivAt (fun t => errors q (curve H X t)) (jac q H X) 0 := by
  refine hasDerivAt_pi.mpr fun k => hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun j => ?_
  by_cases u : 0<k.val ∧ i≠j
  · simp only [errors,jac,ite_eq_left u]
    exact deriv_row _ _ _ _ _
  simp only [errors,jac,ite_eq_right u]
  exact hasDerivAt_const _ _

theorem derivative (q : ℕ) (H : Mat I) (X : Vel I) :
    linear q H X=(jac q H X,jac q (tr H) (rev X)) := by
  have a : HasDerivAt (fun t : ℝ => t • X) X 0 := by
    simpa using (hasDerivAt_id' (0:ℝ)).smul_const X
  have k : HasFDerivAt (field q H) (linear q H) ((0:ℝ) • X) := by
    rw [zero_smul];exact (strict q H).hasFDerivAt
  exact (k.comp_hasDerivAt (l:=field q H) (l':=linear q H) (f:=fun t : ℝ => t • X) 0 a).unique ((deriv_errors q H X).prodMk (deriv_errors q (tr H) (rev X)))

theorem tangent_derivative :
    Tangent q o H X ↔ Flat o X ∧ linear q H X=0 := by
  rw [Tangent,derivative,Prod.mk_eq_zero,jac_kernel,jac_kernel]

theorem along_zero (t : Solution q o H) {X : Vel I} (b : Flat o X)
    (k : ∀ r : ℝ,Solution q o (step H (r • X))) :
    linear q H X=0 := by
  have w : (fun r : ℝ => field q H (r • X)) = fun _ => 0 :=
    funext fun r => (field_zero t.1 (b.smul r)).mpr (k r)
  have a : HasDerivAt (fun t : ℝ => t • X) X 0 := by
    simpa using (hasDerivAt_id' (0:ℝ)).smul_const X
  have y : HasFDerivAt (field q H) (linear q H) ((0:ℝ) • X) := by
    rw [zero_smul];exact (strict q H).hasFDerivAt
  have d : HasDerivAt (fun r : ℝ => field q H (r • X)) (linear q H X) 0 :=
    y.comp_hasDerivAt (l:=field q H) (l':=linear q H) (f:=fun t : ℝ => t • X) 0 a
  rw [w] at d
  exact d.unique (hasDerivAt_const _ _)

end
end PhasePowers
