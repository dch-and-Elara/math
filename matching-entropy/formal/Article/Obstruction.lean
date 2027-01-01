import Article.Parity

namespace MatchingEntropy
open Finset MFS.MatroidEntropyGeneral
open scoped Classical BigOperators Topology
noncomputable section
set_option maxHeartbeats 1250000
variable {E V J K : Type}

namespace Net
variable {G : Net V E} [Fintype E] {x : E → ℝ}

variable {y : E→ℝ} {s : Finset E} {v : V}

omit [Fintype E] in
theorem partition_level {i j : E} (a : y i + y j = 0) :
    ((if y i=(-1/2:ℝ) then 1 else 0) + (if y j=(-1/2:ℝ) then 1 else 0) : ℕ)
      = if |y i|=1/2 ∨ |y j|=1/2 then 1 else 0 := by
  have b : y j= -y i := by linarith
  simp only [b,abs_neg,or_self,abs_eq (by norm_num : (0:ℝ)≤1/2)]
  split_ifs <;> first | omega | grind

def region (G : Net V E) (s : Finset E) (y : E→ℝ) :=
  G.nodes (s.filter fun e => |y e|=1/2)

omit [Fintype E] in
theorem region_iff {w} (k : w∈G.verts) {i j} (e : s∩G.star w={i,j}) :
    w∈G.region s y ↔ |y i|=1/2 ∨ |y j|=1/2 := by
  have m : s.filter (fun e => |y e|=1/2) ∩ G.star w =
      (s∩G.star w).filter (fun e => |y e|=1/2) := by ext;simp;tauto
  rw [region,nodes,mem_filter,m,e];simp [k,Finset.Nonempty]

omit [Fintype E] in
theorem Spike.block (h : G.Spike s v y) (k : s⊆G.live) (hv : v∈G.nodes s) :
    Odd (G.region s y).card ∧
    ∀ w∈G.region s y, ∀ e∈s∩G.star w, |y e|=1/2 := by
  have z (w) (hw : w∈G.nodes s) : ∃ i j, i≠j ∧ s∩G.star w={i,j} ∧
      ((w=v ∧ y i=1/2 ∧ y j=1/2) ∨ (w≠v ∧ y i+y j=0)) := by
    obtain ⟨i,j,n,b,a⟩ := h w hw
    refine ⟨i,j,n,b,?_⟩
    split at a
    next r =>
      subst w
      have m := h.same k hv n b a
      exact Or.inl ⟨rfl,by linarith,by linarith⟩
    next q => exact Or.inr ⟨q,a⟩
  have sub : G.region s y ⊆ G.nodes s := by
    intro w hw
    obtain ⟨a,i,b⟩ := mem_filter.mp hw
    obtain ⟨d,l⟩ := mem_inter.mp b
    exact mem_filter.mpr ⟨a,i,mem_inter.mpr ⟨(mem_filter.mp d).1,l⟩⟩
  constructor
  · have m : (G.region s y).card = 1 + 2*(atLevel s y (-1/2)).card := by
      have u := level_total k y (-1/2)
      have b : (G.nodes s).filter (·∈G.region s y)= G.region s y :=
        filter_mem_eq_inter.trans (inter_eq_right.mpr sub)
      rw [←u]
      conv_rhs => lhs;rw [←show ∑ w∈G.nodes s, (if w=v then 1 else (0:ℕ))=1 by simp [hv]]
      rw [←sum_add_distrib]
      conv_lhs => rw [←b,card_filter]
      apply sum_congr rfl
      intro w hw
      obtain ⟨i,j,n,d,a⟩ := z w hw
      rw [at_count n d]
      simp only [region_iff (y:=y) (mem_filter.mp hw).1 d]
      rcases a with ⟨q,r,t⟩|⟨q,r⟩
      · norm_num [r,t,q]
      rw [partition_level r,ite_eq_right q,zero_add]
    rw [m,Nat.odd_iff];omega
  intro w hw e he
  obtain ⟨i,j,n,d,a⟩ := z w (sub hw)
  have g := (region_iff (y:=y) (mem_filter.mp (sub hw)).1 d).mp hw
  have l : |y i|=|y j| := by
    rcases a with ⟨_,m,t⟩|⟨_,m⟩
    · rw [m,t]
    rw [show y i= -y j by linarith,abs_neg]
  rw [d,mem_insert,mem_singleton] at he
  rcases he with rfl|rfl <;> grind

theorem Poly.noninj (a : G.Poly x) (u : (frac x).Nonempty) :
    ¬ Function.Injective (G.incidence (frac x)) := by
  intro j
  obtain ⟨i,b⟩ := u
  obtain ⟨v,kv,hv⟩ := (G.live_iff _).mp (a.frac_sub b)
  have va : v∈G.nodes (frac x) := mem_filter.mpr ⟨kv,i,mem_inter.mpr ⟨b,hv⟩⟩
  obtain ⟨y,h⟩ := a.spike j v
  obtain ⟨o,r⟩ := Spike.block h a.frac_sub va
  let T := G.region (frac x) y
  have sub : T⊆G.verts := filter_subset _ _
  have s : ∑ e∈G.cut T,x e=0 := by
    apply sum_eq_zero
    intro e he
    apply le_antisymm _ (a.nn e)
    by_contra! p
    obtain ⟨w,g⟩ := card_eq_one.mp ((G.crossing T e).mp he)
    obtain ⟨m,t⟩ := mem_filter.mp (show w∈G.ends T e by rw [g];simp)
    have b : w∈G.nodes (frac x) := by
      obtain ⟨d,f,l⟩ := mem_filter.mp m
      exact mem_filter.mpr ⟨d,f,mem_inter.mpr ⟨(mem_filter.mp (mem_inter.mp l).1).1,
        (mem_inter.mp l).2⟩⟩
    have n := a.touch b t p
    have q := r w m e (mem_inter.mpr ⟨n,t⟩)
    have c : G.ends T e=G.ends G.verts e := by
      refine Subset.antisymm (G.inside sub e) ?_
      intro w hw
      obtain ⟨d,l⟩ := mem_filter.mp hw
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨d,e,mem_inter.mpr ⟨mem_filter.mpr ⟨n,q⟩,l⟩⟩,l⟩
    have k := (G.crossing _ _).mp he
    rw [c,G.active,ite_eq_left (a.frac_sub n)] at k
    contradiction
  have k := a.odd T sub o
  rw [s] at k;norm_num at k

end Net
end
end MatchingEntropy
