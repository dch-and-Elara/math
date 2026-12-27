import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

noncomputable section
namespace Network.Align
open Finset

/-- Squared norm in bidegree (l-k,k) in a rotation of a vector of chaos
    degree l with squared norm a. The first argument is the mixing variance. -/
def bidegree (u a : ℝ) (l k : ℕ) := u^k * (1-u)^(l-k) * (l.choose k : ℝ) * a

theorem binomial_energy (u a : ℝ) (l : ℕ) :
    ∑ k ∈ range (l+1), bidegree u a l k = a := by
  unfold bidegree
  rw [← sum_mul,← add_pow,show u + (1-u) = 1 by ring,one_pow,one_mul]

theorem binomial_variance (u a : ℝ) (l : ℕ) :
    (∑ k ∈ range (l+1), if k = 0 then 0 else bidegree u a l k) =
      (1-(1-u)^l)*a := by
  have he (k : ℕ) : (if k = 0 then 0 else bidegree u a l k) =
      bidegree u a l k - (if k = 0 then bidegree u a l k else 0) := by
    split <;> simp
  simp_rw [he]
  rw [sum_sub_distrib,binomial_energy,sum_ite_eq']
  simp [bidegree]
  ring

theorem binomial_first (u a : ℝ) (l : ℕ) :
    (∑ k ∈ range (l+1), if k = 1 then bidegree u a l k else 0) =
      l*u*(1-u)^(l-1)*a := by
  rw [sum_ite_eq']
  cases l with
  | zero => simp
  | succ l =>
    rw [ite_eq_left (show 1 ∈ range (l+1+1) by simp)]
    simp [bidegree]
    left
    ring

/-- At the uncorrelated endpoint the nonconstant mass is all degrees
    except zero, and the first-chaos mass is exactly degree one. -/
theorem endpoint (l : ℕ) (a : ℝ) :
    (1-(1-(1:ℝ)^2)^l)*a = (if l = 0 then 0 else a) ∧
    l*(1:ℝ)^2*(1-(1:ℝ)^2)^(l-1)*a = (if l = 1 then a else 0) := by
  cases l with
  | zero => simp
  | succ l => cases l <;> simp

theorem sum_rotation {a : ℕ → ℝ} {t V J : ℝ} (ht : 0 < t)
    (hv : HasSum (fun l => ∑ k ∈ range (l+1), if k = 0 then 0 else bidegree (t^2) (a l) l k)
      (t^2*V))
    (hj : HasSum (fun l => ∑ k ∈ range (l+1), if k = 1 then bidegree (t^2) (a l) l k else 0)
      (t^2*J)) :
    HasSum (fun l => (1-(1-t^2)^l)*a l/t^2) V ∧
    HasSum (fun l => l*t^2*(1-t^2)^(l-1)*a l/t^2) J := by
  have hv' := hv.div_const (t^2)
  have hj' := hj.div_const (t^2)
  rw [mul_div_cancel_left₀ _ (pow_ne_zero _ ht.ne')] at hv' hj'
  exact ⟨hv'.congr_fun (fun l => by rw [binomial_variance]),
    hj'.congr_fun (fun l => by rw [binomial_first])⟩

#print axioms sum_rotation
#print axioms endpoint
end Network.Align