import Article.Metric

namespace PhasePowers
open Finset
open scoped Classical BigOperators ComplexConjugate Topology
noncomputable section
set_option maxHeartbeats 1300000
variable {I J : Type} {q : ℕ} {z w b : ℂ} {ε δ : ℝ}

variable [Fintype I] {o : I} {H K : Mat I} {R S : Finset I} {i h : I} {m : ℕ}

def hq (q : ℕ) := harmonic (q-1)
def eta (q : ℕ) : ℝ := 1/(16000000*(q:ℝ)^2*(q-1))
def delta (q : ℕ) (ε : ℝ) := 2*Real.sqrt (((q:ℝ)-1)*ε)
def radius (q : ℕ) (ε : ℝ) := 2*Real.sqrt (Real.exp (hq q*ε)-1)

theorem hq_ge (a : 2≤q) : 1≤hq q := by
  have k := single_le_sum (f:=fun i : ℕ => (1:ℝ)/(i+1))
    (fun _ _ => by positivity) (show 0∈range (q-1) from mem_range.mpr (by omega))
  simpa [hq,harmonic] using k

theorem exp_le {s : ℝ} (a : 0 ≤ s) (b : s≤1) : Real.exp s-1 ≤ 2*s := by
  have z := Real.abs_exp_sub_one_le (by rwa [abs_of_nonneg a] : |s|≤1)
  rw [abs_of_nonneg a] at z
  exact (le_abs_self _).trans z

theorem radius_le (a : 2≤q) (e : 0≤ε) (u : hq q*ε < 1/1000000000) :
    radius q ε ≤ 2*Real.sqrt (2*hq q*ε) ∧ radius q ε < 1/10000 := by
  have z : 0≤hq q*ε := mul_nonneg (by linarith [hq_ge a]) e
  have s : radius q ε ≤ 2*Real.sqrt (2*hq q*ε) := by
    unfold radius
    rw [mul_assoc 2]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith [exp_le z (by linarith)]))
      (by norm_num)
  refine ⟨s,?_⟩
  have g : 0≤2*hq q*ε := by linarith
  exact lt_of_le_of_lt s (by nlinarith [Real.sq_sqrt g])

theorem harmonic_ready (a : 2≤q) (n : Fintype.card I=2*q) (t : Torus o H)
    (b : hq q*residual q H < 1/1000000000) :
    Ready q (residual q H) (radius q (residual q H)) o H := by
  have e := nonneg q H
  have u := hq_ge a
  have s : 0≤hq q*residual q H := mul_nonneg (by linarith) e
  refine ⟨a,n,e,by nlinarith,by unfold radius;positivity,
    by linarith [(radius_le a e b).2],t,(actual _ _).1,(actual _ _).2,?_⟩
  intro v m
  have r : 0≤Real.exp (hq q * residual q H)-1 := by linarith [Real.add_one_le_exp (hq q*residual q H)]
  have k := m.cumulative (n:=q-1) (by omega)
  unfold radius;rw [mul_pow,Real.sq_sqrt r];unfold hq;linarith

theorem eta_pos (a : 2≤q) : 0<eta q := by
  have p : (2:ℝ)≤q := by exact_mod_cast a
  have v : 0<(q:ℝ)-1 := by linarith
  unfold eta;positivity

theorem regular_ready (a : 2≤q) (n : Fintype.card I=2*q) (t : Torus o H)
    (b : residual q H < eta q) :
    Ready q (residual q H) (delta q (residual q H)) o H := by
  have p : (2:ℝ)≤q := by exact_mod_cast a
  have v : 0<(q:ℝ)-1 := by linarith
  have e := nonneg q H
  have w := (lt_div_iff₀ (show 0<16000000*(q:ℝ)^2*(q-1) by positivity)).mp b
  have f : ((q:ℝ)-1)*residual q H < 1/16000000 := by
    have r : 1≤(q:ℝ)^2 := by nlinarith
    linarith [mul_le_mul_of_nonneg_right r (mul_nonneg v.le e)]
  have l : residual q H ≤ 1/100 := by nlinarith
  have z := Real.sq_sqrt (mul_nonneg v.le e)
  refine ⟨a,n,e,l,by unfold delta;positivity,by unfold delta;nlinarith,
    t,(actual _ _).1,(actual _ _).2,?_⟩
  intro x g
  have d := g.flat e (by linarith)
  rw [Nat.cast_sub (by omega),Nat.cast_one] at d
  rw [delta,mul_pow,z];linarith

end
end PhasePowers
