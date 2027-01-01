import Article.Score

namespace MatchingEntropy
open Finset MFS.MatroidEntropyGeneral
open scoped Classical BigOperators Topology
noncomputable section
set_option maxHeartbeats 1250000
variable {E V J K : Type}

def product [Fintype J] (p : J→E→ℝ) (f : J→E) := ∏ j,p j (f j)

variable [Fintype J] [DecidableEq J] [Fintype E] {p : J→E→ℝ}

theorem prod_prob (h : ∀ j,Prob (p j)) : Prob (product p) := by
  refine ⟨fun f => prod_nonneg fun j _ => (h j).nonneg _,?_⟩
  unfold product
  rw [←Fintype.prod_sum p];simp only [fun j => (h j).total,prod_const_one]

theorem prod_one (h : ∀ j,Prob (p j)) (i : J) (g : E→ℝ) :
    ∑ f,product p f*g (f i) = ∑ e,p i e*g e := by
  let r (j : J) (e : E) := p j e * (if i=j then g e else 1)
  have k (f : J→E) : ∏ j,r j (f j)=product p f*g (f i) := by
    simp only [r,prod_mul_distrib,product,prod_ite_eq,mem_univ,↓reduceIte]
  have m (j : J) : ∑ e,r j e = if i=j then ∑ e,p i e*g e else 1 := by
    by_cases a : i=j
    · subst j;simp [r]
    simp [r,a,(h j).total]
  have a := Fintype.prod_sum r
  simp only [m,k,prod_ite_eq,mem_univ,↓reduceIte] at a
  exact a.symm

theorem prod_expect (h : ∀ j,Prob (p j)) (g : E→ℝ) :
    ∑ f,product p f*(∑ j,g (f j)) = ∑ j,∑ e,p j e*g e := by
  simp only [Finset.mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => prod_one h i g

omit [DecidableEq J] [Fintype E] in
theorem prod_score {f : J→E} (h : product p f≠0) :
    score (product p f) = ∑ j,score (p j (f j)) := by
  unfold score product
  rw [Real.log_prod (fun i hi => (prod_ne_zero_iff.mp h i hi)),sum_neg_distrib]

end
end MatchingEntropy
