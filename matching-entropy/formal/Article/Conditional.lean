import Article.Comparison
import Article.Join

namespace MatchingEntropy
open Finset MFS.MatroidEntropyGeneral
open scoped Classical BigOperators Topology
noncomputable section
set_option maxHeartbeats 1250000
variable {E V J K : Type}

variable [Fintype J] [Fintype K] [Fintype E] {W : Type} [Fintype W]

theorem conditional_entropy {p : J→ℝ} (a : Prob p) {f : J→K} {g : J→W} {r : E→ℝ}
    {u : K→E} {v : W→E}
    (d : Common (push p f) (push p g) u v r)
    (t : ∀ i,p i≠0 → u (f i)=v (g i))
    (j : ∀ i k,p i≠0 → p k≠0 → f i=f k → g i=g k → i=k) :
    entropy p ≤ entropy (push p f) + entropy (push p g) - entropy r := by
  let q := push p f
  let w := push p g
  let z := joint q w u v r
  have m (i) (k : p i≠0) : z (f i,g i) ≠ 0 ∧
      score (z (f i,g i)) = score (q (f i))+score (w (g i))-score (r (u (f i))) := by
    have b : q (f i) ≠ 0 := (lt_of_lt_of_le ((a.nonneg i).lt_of_ne k.symm) (weight a f i)).ne'
    have c : w (g i) ≠ 0 := (lt_of_lt_of_le ((a.nonneg i).lt_of_ne k.symm) (weight a g i)).ne'
    have h := (d.pos b).ne'
    simp only [z,joint,t i k,↓reduceIte]
    rw [←t i k]
    exact ⟨div_ne_zero (mul_ne_zero b c) h,by rw [score_div (mul_ne_zero b c) h,score_mul b c]⟩
  have h : entropy r = ∑ i,p i*score (r (u (f i))) := by
    rw [score_eq,←push_sum p f (fun i => score (r (u i))),
      ←push_sum (push p f) u (fun i => score (r i)),d.fst]
  refine (comparison a d.ok (fun i => (f i,g i))
    (fun i l hi hl e => j i l hi hl (congrArg Prod.fst e) (congrArg Prod.snd e))
    (fun i k => (m i k).1)).trans_eq ?_
  rw [h,score_eq,score_eq,push_sum p f (fun i => score (q i)),push_sum p g (fun i => score (w i)),
    ←sum_add_distrib,←sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [←mul_add,←mul_sub]
  by_cases b : p i=0
  · simp [b]
  exact congrArg (p i * ·) (m i b).2

end
end MatchingEntropy
