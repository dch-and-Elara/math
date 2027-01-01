import Article.Family

namespace MatchingEntropy
open Finset MFS.MatroidEntropyGeneral
open scoped Classical BigOperators Topology
noncomputable section
set_option maxHeartbeats 1250000
variable {E V J K : Type}

variable [Fintype J] {p : J→ℝ} {T : Type}

def score (u : ℝ) := -Real.log u

theorem score_eq (p : J→ℝ) : entropy p = ∑ j,p j*score (p j) := by
  simp only [entropy,naturalShannon,score,neg_mul,mul_neg]

theorem score_mul {a b : ℝ} (h : a≠0) (k : b≠0) : score (a*b)=score a+score b := by
  unfold score;rw [Real.log_mul h k];ring

theorem score_div {a b : ℝ} (h : a≠0) (k : b≠0) : score (a/b)=score a-score b := by
  unfold score;rw [Real.log_div h k];ring

theorem rel {x y : ℝ} (hx : 0≤x) (hy : 0≤y) (s : x≠0 → y≠0) :
    F x ≤ x*score y + y - x := by
  rcases hx.eq_or_lt with a|a
  · simp [←a,hy]
  have b := hy.lt_of_ne (s a.ne').symm
  have g := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos b a)) hx
  rw [Real.log_div b.ne' a.ne',mul_sub,mul_sub,mul_div_cancel₀ _ a.ne'] at g
  rw [F_eq,score];linarith

theorem gibbs (a : Prob p) {q : J→ℝ} (b : Prob q) (s : ∀ i,p i≠0 → q i≠0) :
    entropy p ≤ ∑ i,p i*score (q i) := by
  have k := sum_le_sum (s:=univ) (fun i _ => rel (a.nonneg i) (b.nonneg i) (s i))
  rw [sum_sub_distrib,sum_add_distrib,a.total,b.total,add_sub_cancel_right] at k
  exact k

theorem weight (a : Prob p) (f : J→T) (i : J) : p i ≤ push p f (f i) :=
  single_le_sum (f:=p) (fun _ _ => a.nonneg _) (mem_filter.mpr ⟨mem_univ _,rfl⟩)

theorem weighted {p : J→ℝ} {a b : J→ℝ} (h : ∀ j,p j≠0 → a j=b j) :
    ∑ j,p j*a j = ∑ j,p j*b j :=
  sum_congr rfl fun j _ => by
    by_cases k : p j=0
    · simp [k]
    rw [h j k]

theorem push_weight {f : J→T} (i : J) (h : p i≠0)
    (u : ∀ i j,p i≠0 → p j≠0 → f i=f j → i=j) : push p f (f i) = p i := by
  unfold push
  refine sum_eq_single_of_mem i (mem_filter.mpr ⟨mem_univ _,rfl⟩) ?_
  exact fun j hj n => Classical.byContradiction fun v => n (u j i v h (mem_filter.mp hj).2)

theorem no_loss [Fintype T] (p : J→ℝ) (f : J→T)
    (u : ∀ i j,p i≠0 → p j≠0 → f i=f j → i=j) :
    entropy (push p f) = entropy p := by
  rw [score_eq,score_eq,push_sum p f (fun i => score (push p f i))]
  exact weighted fun j hj => congrArg score (push_weight j hj u)

theorem recode {f : J→T} {g : T→Finset E} {a : J→Finset E}
    (h : ∀ j,p j≠0 → g (f j) = a j) [Fintype T] (e : E) :
    ∑ i,push p f i * coord (g i) e = ∑ j,p j*coord (a j) e := by
  rw [push_sum p f (fun i => coord (g i) e)]
  exact weighted fun j hj => by rw [h j hj]


end
end MatchingEntropy
