import Mathlib
import Article.SharedHessianLinearOps
import Article.SharedGibbsNeighborhood
import Article.SharedCovTraceAtMaximum

namespace MatchingEntropy
open Finset MFS.MatroidEntropyGeneral
open scoped Classical BigOperators Topology
noncomputable section
set_option maxHeartbeats 1250000
variable {E V J K : Type}

abbrev Distribution (J : Type) := J → ℝ
def Prob [Fintype J] (p : Distribution J) := (∀ i, 0 ≤ p i) ∧ ∑ i,p i=1

variable [Fintype J] {p : Distribution J}

theorem Prob.nonneg (h : Prob p) (i) : 0 ≤ p i := h.1 i
theorem Prob.total (h : Prob p) : ∑ i, p i = 1 := h.2
theorem Prob.le_one (h : Prob p) (i) : p i ≤ 1 :=
  (single_le_sum (f:=p) (fun _ _ => h.nonneg _) (mem_univ i)).trans h.total.le

abbrev F (x : ℝ) := entryF x
abbrev B (x : ℝ) := entryB x
abbrev entropy (p : J → ℝ) := naturalShannon p

theorem F_eq (x : ℝ) : F x = -x * Real.log x := rfl
theorem B_eq (x : ℝ) : B x = F (1-x) := rfl

@[simp] theorem f0 : F 0=0 := by simp [F_eq]
@[simp] theorem f1 : F 1=0 := by simp [F_eq]
@[simp] theorem b0 : B 0=0 := by simp [B_eq]
@[simp] theorem b1 : B 1=0 := by simp [B_eq]

theorem Fpos {x : ℝ} (a : 0≤x) (b : x≤1) : 0≤F x := Real.negMulLog_nonneg a b
theorem Bpos {x : ℝ} (a : 0≤x) (b : x≤1) : 0≤B x :=
  Fpos (sub_nonneg.mpr b) (by linarith)

theorem Fprod (a b : ℝ) : F (a*b) = b*F a+a*F b := by
  by_cases u : a=0
  · simp [u]
  by_cases v : b=0
  · simp [v]
  rw [F_eq,F_eq,F_eq,Real.log_mul u v];ring

theorem Fdiv {a b : ℝ} (p : b≠0) : F (a/b) = (F a - (a/b)*F b)/b := by
  have e := Fprod (a/b) b
  rw [div_mul_cancel₀ _ p] at e
  exact (eq_div_iff p).mpr (by linarith)

theorem Fcont : Continuous F := by
  simpa only [show F = Real.negMulLog from by ext;simp [F,entryF,Real.negMulLog]] using
    Real.continuous_negMulLog
theorem Bcont : Continuous B := Fcont.comp (continuous_const.sub continuous_id)

theorem entropy_cont : Continuous (entropy (J:=J)) :=
  continuous_finsetSum univ fun i _ => Fcont.comp (continuous_apply i)

theorem entropy_nonneg (h : Prob p) : 0≤entropy p :=
  sum_nonneg fun i _ => Fpos (h.nonneg i) (h.le_one i)

theorem entropy_concave {q : J → ℝ} (a : Prob p) (b : Prob q)
    {u v : ℝ} (hu : 0≤u) (hv : 0≤v) (e : u+v=1) :
    u*entropy p+v*entropy q ≤ entropy (u • p + v • q) := by
  unfold entropy naturalShannon
  rw [mul_sum,mul_sum,←sum_add_distrib]
  apply sum_le_sum
  intro i _
  have h := Real.concaveOn_negMulLog.2 (show p i∈Set.Ici 0 from a.1 i)
    (show q i∈Set.Ici 0 from b.1 i) hu hv e
  simpa only [Real.negMulLog,Pi.add_apply,Pi.smul_apply,smul_eq_mul,neg_mul] using h

def push (p : Distribution J) (h : J→K) (b : K) : ℝ := ∑ j with h j=b,p j

theorem push_nonneg (w : Prob p) (h : J→K) (k) : 0 ≤ push p h k :=
  sum_nonneg fun i _ => w.nonneg i

theorem push_sum [Fintype K] (p : J→ℝ) (h : J→K) (a : K→ℝ) :
    ∑ b, push p h b*a b = ∑ j, p j*a (h j) := by
  rw [←sum_fiberwise univ h (fun j => p j*a (h j))]
  exact sum_congr rfl fun b _ => by
    rw [push,sum_mul]
    exact sum_congr rfl fun j hj => by rw [(mem_filter.mp hj).2]

theorem pushed [Fintype K] (w : Prob p) (h : J→K) : Prob (push p h) :=
  ⟨push_nonneg w h,(sum_fiberwise univ h p).trans w.total⟩

end
end MatchingEntropy
