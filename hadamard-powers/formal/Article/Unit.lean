import Mathlib

namespace PhasePowers
open Finset
open scoped Classical BigOperators ComplexConjugate Topology
noncomputable section
set_option maxHeartbeats 1300000
variable {I J : Type} {q : ℕ} {z w b : ℂ} {ε δ : ℝ}

def On (z : ℂ) := ‖z‖=1
def UnitVec (v : I→ℂ) := ∀ i,On (v i)

namespace On
theorem norm (a : On z) : ‖z‖=1 := a
theorem nz (a : On z) : z≠0 := norm_ne_zero_iff.mp (by rw [a.norm];norm_num)

theorem one : On 1 := norm_one
theorem mul (a : On z) (d : On w) : On (z*w) := by simp [On,a.norm,d.norm]
theorem div (a : On z) (d : On w) : On (z/w) := by simp [On,a.norm,d.norm]
theorem inv (a : On z) : On z⁻¹ := by simp [On,a.norm]
theorem pow (a : On z) (k : ℕ) : On (z^k) := by simp [On,a.norm]
theorem star (a : On z) : conj z=z⁻¹ := by simp [Complex.inv_def,Complex.normSq_eq_norm_sq,a.norm]
theorem scale (a : On z) (w : ℂ) : ‖z*w‖=‖w‖ := by simp [a.norm]
theorem quotient (a : On z) (w : ℂ) : ‖w/z‖=‖w‖ := by simp [a.norm]
theorem cancel (a : On z) (w y : ℂ) : ‖w/z-y/z‖=‖w-y‖ := by rw [←sub_div,a.quotient]

theorem diff (a : On z) (b : On w) (k : ℕ) :
    ‖z^k-w^k‖ ≤ k*‖z-w‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,pow_succ,show z^k*z-w^k*w=z^k*(z-w)+(z^k-w^k)*w by ring]
    refine (norm_add_le _ _).trans ?_
    rw [(a.pow _).scale,norm_mul,b.norm,Nat.cast_succ];linarith

theorem div_one (a : On z) (w : ℂ) : ‖w/z-1‖=‖w-z‖ :=
  by simpa [a.nz] using a.cancel w z

theorem div_flip (a : On z) (b : On w) (u : ℂ) : ‖u/z-u/w‖=‖u‖*‖z-w‖ := by
  rw [div_sub_div _ _ a.nz b.nz,(a.mul b).quotient,mul_comm z u,←mul_sub,norm_mul,norm_sub_rev z]

theorem range (a : On z) (b : On w) : ‖z-w‖ ≤ 2 :=
  (norm_sub_le _ _).trans (by rw [a.norm,b.norm];norm_num)
end On

theorem div_close {x y : ℂ} (a : On w) (d : On x) (c : On y) :
    ‖z/w-x/y‖ ≤ ‖z-x‖+‖w-y‖ := by
  have k := norm_sub_le_norm_sub_add_norm_sub (z/w) (x/w) (x/y)
  rwa [a.cancel,a.div_flip c,d.norm,one_mul] at k

def Moment [Fintype I] (q : ℕ) (ε : ℝ) (v : I→ℂ) :=
  ∀ k : ℕ,0<k → k<q → ‖∑ i,v i^k‖ ≤ ε

def product [Fintype I] (v : I→ℂ) := ∏ i,v i
theorem UnitVec.prod {v : I→ℂ} (a : UnitVec v) (s : Finset I) : On (∏ i∈s,v i) := by
  simp only [On,norm_prod,fun i => (a i).norm,prod_const_one]

theorem UnitVec.all [Fintype I] {v : I→ℂ} (a : UnitVec v) : On (product v) := a.prod _

end
end PhasePowers
