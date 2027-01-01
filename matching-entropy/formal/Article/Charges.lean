import Article.Project

namespace MatchingEntropy
open Finset MFS.MatroidEntropyGeneral
open scoped Classical BigOperators Topology
noncomputable section
set_option maxHeartbeats 1250000
variable {E V J K : Type}

variable [Fintype E] [Fintype K] {x : E→ℝ} {π : E→K} {T : Family K} {q : T→ℝ}

theorem Bscale {a b : ℝ} (l : 0≤a) (u : a≤b) (v : b≤1) :
    a * (B b / b) ≤ B a := by
  by_cases d : b=0
  · simpa [d] using Bpos l (u.trans v)
  have p := (l.trans u).lt_of_ne (Ne.symm d)
  have h := Real.concaveOn_negMulLog.2 (show 1-b∈Set.Ici 0 from sub_nonneg.mpr v)
    (show (1:ℝ) ∈ Set.Ici 0 from (show (0:ℝ)≤1 by norm_num)) (div_nonneg l p.le)
    (sub_nonneg.mpr ((div_le_one p).mpr u)) (show a/b+(1-a/b)=1 by ring)
  simp only [smul_eq_mul,Real.negMulLog_one,mul_zero,add_zero] at h
  rw [show a/b*(1-b)+(1-a/b)*1=1-a by field_simp;ring] at h
  rw [show a * (B b / b)=a/b*B b by ring]
  simpa [B_eq,F_eq,Real.negMulLog] using h

omit [Fintype E] in
theorem charge (s : Finset E) (p : ∀ e,0≤x e) (r : ∑ e∈s,x e≤1) :
    B (∑ e∈s,x e) ≤ ∑ e∈s,B (x e) := by
  let b := ∑ e∈s,x e
  by_cases t : b=0
  · change B b ≤ _
    rw [t,b0]
    exact sum_nonneg fun e he => Bpos (p _) ((single_le_sum (f:=x) (fun i _ => p i) he).trans r)
  have a := sum_le_sum (s:=s) (fun e he =>
    Bscale (p e) (single_le_sum (f:=x) (fun i _ => p i) he) r)
  rw [←sum_mul,mul_div_cancel₀ _ t] at a
  exact a

namespace Net.Map
variable {U : Type} {G : Net V E} {C : Net U K} {f : V→U} (b : G.Map C π f)
include b
theorem W_le (h : x∈hull G.states) {v : V} (g : v∈G.verts) : C.W (f v) (push x π) ≤ G.W v x := by
  have a := necessary h
  have u := necessary (b.feasible h)
  let w := fun e => if e∉G.star v then B (x e) else 0
  have t : G.W v x=∑ i,∑ e with π e=i,w e := by rw [sum_fiberwise univ π w];simp [W,w,sum_filter]
  rw [t,W,sum_filter]
  apply sum_le_sum
  intro i _
  split
  next k =>
    refine (charge _ a.nn (u.one i)).trans_eq ?_
    refine sum_congr rfl fun e he => ?_
    by_cases c : e∈G.live
    · have z : e∉G.star v := by
        intro p;apply k;rw [←(mem_filter.mp he).2];exact (b.incidence v g _ c).mpr p
      simp [w,z]
    simp [w,a.dead e c]
  exact sum_nonneg (fun e _ => by unfold w;split;exact Bpos (a.nn e) (a.one e);exact le_rfl)

theorem apply_bound (h : x∈hull G.states) {v : V} (a : v∈G.verts) {c : ℝ} (d : 0≤c)
    (u : ∀ y∈hull C.states,C.D y ≤ c*C.W (f v) y) : G.D x≤ c*G.W v x :=
  (b.loss h).trans ((u _ (b.feasible h)).trans (mul_le_mul_of_nonneg_left (b.W_le h a) d))
end Net.Map

end
end MatchingEntropy
