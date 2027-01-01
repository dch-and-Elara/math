import Article.LabelEntropy

namespace MatchingEntropy
open Finset MFS.MatroidEntropyGeneral
open scoped Classical BigOperators Topology
noncomputable section
set_option maxHeartbeats 1250000
variable {E V J K : Type}

variable [Fintype E] [Fintype K] {x : E→ℝ} {π : E→K} {T : Family K} {q : T→ℝ}

theorem comparison [Fintype J] {W : Type} [Fintype W] {p : J→ℝ} {u : W→ℝ}
    (a : Prob p) (b : Prob u) (f : J→W)
    (g : ∀ i j,p i≠0 → p j≠0 → f i=f j → i=j) (s : ∀ i,p i≠0 → u (f i)≠0) :
    entropy p ≤ ∑ i,p i*score (u (f i)) := by
  have h : ∀ i,push p f i ≠0 → u i≠0 := by
    intro i hi
    obtain ⟨j,k,d⟩ := exists_ne_zero_of_sum_ne_zero hi
    rw [←(mem_filter.mp k).2]
    exact s j d
  rw [←no_loss p f g,←push_sum p f (fun i => score (u i))]
  exact gibbs (pushed a f) b h

theorem read_scores {S : Family E} (p : S→ℝ) (g : E→ℝ) :
    ∑ i,p i * (∑ e∈i.val,g e) = ∑ e,mean S p e * g e := by
  simp only [line,sum_mul,Finset.sum_filter]
  rw [sum_comm]
  simp only [mul_sum,ite_mul,zero_mul,←Finset.sum_filter,filter_mem_eq_inter,univ_inter]

namespace Projected
variable (d : Projected π x q)
include d

omit [Fintype K] in
theorem ratio {j : Draw T E} (u : Compatible π j)
    (b : q j.1≠0) (k : ∀ i,x (j.2 i)≠0) :
    sample π x q j≠0 ∧ score (sample π x q j) =
      score (q j.1)+∑ e∈output j,(score (x e)-score (push x π (π e))) := by
  have m : product (assign π x j.1.val) j.2 ≠ 0 := by
    refine prod_ne_zero_iff.mpr fun i _ => ?_
    simp only [assign,conditional,u i,↓reduceIte]
    exact div_ne_zero (k _) (d.base j.1 b i).ne'
  refine ⟨mul_ne_zero b m,?_⟩
  rw [sample,score_mul b m,prod_score m,output,sum_image u.injective.injOn]
  congr 1
  apply sum_congr rfl
  intro i _
  simp only [assign,conditional,u i,↓reduceIte]
  exact score_div (k i) (d.base _ b i).ne'

theorem optimal {S : Family E} {p : S→ℝ} (a : Prob p) (m : mean S p=x) (f : S→Draw T E)
    (u : ∀ i, Compatible π (f i)) (t : ∀ i,output (f i)=i.val)
    (e : push p (fun i => (f i).1) = q) :
    entropy p ≤ entropy q + (entropy x-entropy (push x π)) := by
  have r (i : S) (hi : p i≠0) := d.ratio (u i)
    (show q (f i).1≠0 from by
      have v := weight a (fun i => (f i).1) i
      rw [e] at v
      exact (lt_of_lt_of_le ((a.nonneg i).lt_of_ne hi.symm) v).ne')
    (fun j => by
      rw [←m];apply ne_of_gt;apply nozero a hi
      rw [←t];exact mem_image_of_mem _ (mem_univ _))
  refine (comparison a d.law f (fun i j _ _ eq => Subtype.ext (by rw [←t,←t j,eq]))
    (fun i hi => (r i hi).1)).trans_eq ?_
  let g := fun l => score (x l)-score (push x π (π l))
  have h : entropy q=∑ i,p i*score (q (f i).1) := by
    rw [score_eq,←push_sum p (fun i => (f i).1) (fun i => score (q i)),e]
  have b : entropy x-entropy (push x π) = ∑ i,p i*(∑ l∈i.val,g l) := by
    rw [read_scores,m,score_eq,score_eq,push_sum x π (fun j => score (push x π j))]
    simp only [g,mul_sub,sum_sub_distrib]
  rw [h,b,←sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases w : p i=0
  · simp [w]
  rw [(r i w).2,t,←mul_add]
end Projected

end
end MatchingEntropy
