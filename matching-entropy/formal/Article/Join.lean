import Article.Score

namespace MatchingEntropy
open Finset MFS.MatroidEntropyGeneral
open scoped Classical BigOperators Topology
noncomputable section
set_option maxHeartbeats 1250000
variable {E V J K : Type}

variable [Fintype J] [Fintype K] {p : J→ℝ} {q : K→ℝ} {f : J→E} {g : K→E} {r : E→ℝ}

def joint (p : J→ℝ) (q : K→ℝ) (f : J→E) (g : K→E) (r : E→ℝ) (t : J×K) :=
  if f t.1=g t.2 then p t.1*q t.2 / r (f t.1) else 0

structure Common (p : J→ℝ) (q : K→ℝ) (f : J→E) (g : K→E) (r : E→ℝ) : Prop where
  left : Prob p
  right : Prob q
  fst : push p f=r
  snd : push q g=r

namespace Common
variable (h : Common p q f g r)
include h

theorem pos {i} (a : p i ≠ 0) : 0 < r (f i) := by
  rw [←h.fst];exact lt_of_lt_of_le ((h.left.nonneg i).lt_of_ne a.symm) (weight h.left f i)

theorem sym : Common q p g f r := ⟨h.right,h.left,h.snd,h.fst⟩
omit [Fintype J] [Fintype K] h in
theorem flip (i j) : joint p q f g r (i,j) = joint q p g f r (j,i) := by
  simp only [joint]
  by_cases e : f i=g j <;> simp [e,Ne.symm,mul_comm]

theorem row (i) : ∑ j,joint p q f g r (i,j)=p i := by
  by_cases z : p i=0
  · simp [joint,z]
  simp only [joint,eq_comm (a:=f i),←sum_filter,←sum_div,←Finset.mul_sum]
  rw [show ∑ j with g j=f i,q j=r (f i) from congrFun h.snd _,mul_div_cancel_right₀ _ (h.pos z).ne']

theorem col (j) : ∑ i,joint p q f g r (i,j)=q j := by
  exact (sum_congr rfl (fun i _ => Common.flip (p:=p) (q:=q) (f:=f) (g:=g) (r:=r) i j)).trans (h.sym.row j)

theorem ok : Prob (joint p q f g r) := by
  constructor
  · rintro ⟨i,j⟩
    unfold joint;split
    · exact div_nonneg (mul_nonneg (h.left.nonneg i) (h.right.nonneg j))
        (by rw [←h.fst];exact push_nonneg h.left _ _)
    exact le_rfl
  rw [Fintype.sum_prod_type];simp only [h.row,h.left.total]

theorem first (a : J→ℝ) :
    ∑ ij,joint p q f g r ij*a ij.1 = ∑ i,p i*a i := by
  rw [Fintype.sum_prod_type];simp only [←Finset.sum_mul,h.row]

theorem second (a : K→ℝ) :
    ∑ ij,joint p q f g r ij*a ij.2 = ∑ j,q j*a j := by
  rw [Fintype.sum_prod_type,sum_comm];simp only [←Finset.sum_mul,h.col]

omit [Fintype J] [Fintype K] h in
theorem supp {ij} (a : joint p q f g r ij≠0) :
    f ij.1=g ij.2 ∧ p ij.1≠0 ∧ q ij.2≠0 ∧ r (f ij.1)≠0 := by
  unfold joint at a;split at a
  next e =>
    exact ⟨e,fun k => a (by simp [k]),fun k => a (by simp [k]),fun k => a (by simp [k])⟩
  contradiction

theorem info [Fintype E] :
    entropy (joint p q f g r) = entropy p+entropy q-entropy r := by
  rw [score_eq,score_eq,score_eq,score_eq,←h.first (fun i => score (p i)),
    ←h.second (fun j => score (q j))]
  have k : ∑ e,r e*score (r e) = ∑ i,p i*score (r (f i)) := by
    simpa only [h.fst] using push_sum p f (fun i => score (r i))
  rw [k,←h.first (fun i => score (r (f i))),←sum_add_distrib,←sum_sub_distrib]
  apply sum_congr rfl
  intro ij _
  by_cases z : joint p q f g r ij=0
  · simp [z]
  obtain ⟨a,b,c,d⟩ := supp z
  rw [←mul_add,←mul_sub]
  congr 1
  rw [joint,ite_eq_left a,score_div (mul_ne_zero b c) d,score_mul b c]
end Common

end
end MatchingEntropy
