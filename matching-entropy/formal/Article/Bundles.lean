import Article.Products
import Article.Realize

namespace MatchingEntropy
open Finset MFS.MatroidEntropyGeneral
open scoped Classical BigOperators Topology
noncomputable section
set_option maxHeartbeats 1250000
variable {E V J K : Type}

variable [Fintype E] [Fintype K] {x : E→ℝ} {π : E→K} {T : Family K} {q : T→ℝ}

def conditional (π : E→K) (x : E→ℝ) (i : K) (e : E) :=
  if π e=i then x e / push x π i else 0

abbrev Draw (T : Family K) (E : Type) := Σ m : T, m.val→E

def assign (π : E→K) (x : E→ℝ) (M : Finset K) (i : M) := conditional π x i.val
def sample (π : E→K) (x : E→ℝ) (q : T→ℝ) (j : Draw T E) :=
  q j.1 * product (assign π x j.1.val) j.2

def Compatible (π : E→K) (j : Draw T E) := ∀ i, π (j.2 i) = i.val
def output (j : Draw T E) := univ.image j.2

structure Projected (π : E→K) (x : E→ℝ) (q : T→ℝ) : Prop where
  nn : ∀ e,0≤x e
  prob : Prob q
  agrees : mean T q = push x π

namespace Projected
variable (d : Projected π x q)
include d

omit [Fintype K] in
theorem base (m : T) (u : q m ≠ 0) (i : m.val) : 0 < push x π i.val := by
  rw [←d.agrees];exact nozero d.prob u i.property

omit [Fintype K] in
theorem factors (m : T) (u : q m≠0) (i : m.val) : Prob (assign π x m.val i) := by
  have k := d.base m u i
  refine ⟨fun e => ?_,?_⟩
  · unfold assign conditional;split
    · exact div_nonneg (d.nn _) k.le
    exact le_rfl
  simp only [assign,conditional,←sum_filter,←sum_div]
  exact div_self k.ne'

theorem mass (m : T) : ∑ f : m.val→E,sample π x q ⟨m,f⟩ = q m := by
  change ∑ f : m.val→E,q m * product (assign π x m.val) f = _
  rw [←Finset.mul_sum]
  by_cases h : q m=0
  · rw [h,zero_mul]
  rw [(prod_prob (d.factors m h)).total,mul_one]

theorem law : Prob (sample π x q) := by
  refine ⟨?_,?_⟩
  · rintro ⟨m,f⟩
    change 0 ≤ q m * product (assign π x m.val) f
    by_cases h : q m=0
    · rw [h,zero_mul]
    exact mul_nonneg (d.prob.nonneg m) ((prod_prob (d.factors m h)).nonneg _)
  rw [Fintype.sum_sigma];simp only [d.mass,d.prob.total]

omit d [Fintype K] in
theorem compatible {j : Draw T E} (h : sample π x q j≠0) : Compatible π j := by
  intro i
  have b : product (assign π x j.1.val) j.2 ≠ 0 := right_ne_zero_of_mul h
  have t := prod_ne_zero_iff.mp b i (mem_univ _)
  by_contra k
  simp [assign,conditional,k] at t

theorem expect (g : E→ℝ) :
    ∑ j,sample π x q j * (∑ i,g (j.2 i)) = ∑ e,x e*g e := by
  let a := fun i => ∑ e,conditional π x i e*g e
  have step (m : T) : ∑ f : m.val→E, sample π x q ⟨m,f⟩ * (∑ i,g (f i)) =
      q m * (∑ i∈m.val,a i) := by
    simp only [sample,mul_assoc,←Finset.mul_sum]
    by_cases u : q m=0
    · simp [u]
    rw [prod_expect (d.factors m u),←sum_attach m.val a]
    rfl
  rw [Fintype.sum_sigma]
  simp only [step]
  have r (m : T) : ∑ i∈m.val,a i = ∑ i,coord m.val i * a i := by
    simp [coord]
  simp only [r,mul_sum,←mul_assoc]
  rw [sum_comm]
  have h : (∑ i,∑ j : T,q j * coord j.val i*a i) = ∑ i,push x π i*a i := by
    simp only [←Finset.sum_mul,←point,d.agrees]
  rw [h,←sum_fiberwise univ π (fun e => x e*g e)]
  refine sum_congr rfl fun i _ => ?_
  simp only [a,conditional,ite_mul,zero_mul,←sum_filter,mul_sum]
  refine sum_congr rfl fun e he => ?_
  by_cases z : x e=0
  · simp [z]
  have y : 0<push x π i := lt_of_lt_of_le ((d.nn e).lt_of_ne (Ne.symm z))
    (single_le_sum (f:=x) (fun _ _ => d.nn _) he)
  rw [←mul_assoc,mul_div_cancel₀ _ y.ne']
end Projected

end
end MatchingEntropy
