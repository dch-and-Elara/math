import Article.Pin

namespace Multislice
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 910000

variable {I B P G : Type} [Fintype P] [AddCommGroup G]
  {S : Finset (Word I B)} {f : Word I B → G} {R : Finset I} {μ : P → ℕ}

def twos (μ : P → ℕ) := (univ.filter (fun a => μ a=2)).card

theorem two_budget (h : ∀ a, μ a ≤ 2) : budget μ 1 + twos μ = size μ := by
  have e (a) : min 1 (μ a) + (if μ a=2 then 1 else 0) = μ a := by
    have := h a
    split <;> omega
  have k := sum_congr (s₁:=univ) rfl (fun a _ => e a)
  rw [sum_add_distrib,sum_boole,Nat.cast_id] at k
  exact k

theorem two_price (h : ∀ a, μ a ≤ 2) : price μ = 2^twos μ := by
  have e (a) : (μ a).factorial = if μ a=2 then 2 else 1 := by
    have : μ a = 0 ∨ μ a=1 ∨ μ a=2 := by have := h a;omega
    rcases this with k|k|k <;> rw [k] <;> decide
  unfold price twos
  simp_rw [e]
  rw [←prod_filter,prod_const]

theorem fixed_cut (h : sameContent R S) (K : Finset I) (x) :
    sameContent (R \ K) (pin S K x) := by
  intro y hy z hz
  obtain ⟨ys,ye⟩ := mem_pin.mp hy
  obtain ⟨zs,ze⟩ := mem_pin.mp hz
  funext b
  have e := congrFun (h y ys z zs) b
  have k : content (R ∩ K) y b = content (R ∩ K) z b := by
    exact sum_congr rfl fun i hi => by rw [ye i (mem_inter.mp hi).2,ze i (mem_inter.mp hi).2]
  have m (p : Word I B) : content (R \ K) p b + content (R ∩ K) p b = content R p b := by
    rw [content,content,content,←sum_union (by simp [disjoint_left];tauto),sdiff_union_inter]
  have p := m y;have q := m z;omega

theorem tail_marginals [Fintype I] (w : Valid R μ S f) (h : ∀ a, μ a ≤ 2) :
    Marginals S f (twos μ) := by
  intro K l x
  have e := two_budget h
  have k : budget μ 1 + K.card < R.card := by rw [w.len];omega
  have g := compression w k x (fun _ => 0) (fun _ _ => Nat.zero_lt_one)
  rcases (pin S K x).eq_empty_or_nonempty with z|⟨y,hy⟩
  · rw [z,sum_empty]
  have c := g y
  rwa [filter_true_of_mem (fun u hu => total _ (c:=fun _ => 0) (fun _ _ => rfl) (fixed_cut w.fixed K x u hu y hy))] at c

theorem marginal_slice {d : ℕ} (h : Marginals S f (d+1)) (i : I) (b : B) :
    Marginals (slice S i b) f d := by
  intro K l x
  rcases (pin (slice S i b) K x).eq_empty_or_nonempty with z|⟨y,hy⟩
  · rw [z,sum_empty]
  obtain ⟨m,n⟩ := mem_pin.mp hy
  have yb := (mem_slice.mp m).2
  have eq : pin (slice S i b) K x = pin S (insert i K) y := by
    ext u
    simp only [mem_pin,mem_slice,forall_mem_insert,yb]
    have e : (∀ j∈K, u j=x j) ↔ ∀ j∈K,u j=y j :=
      forall_congr' fun j => forall_congr' fun hj => by rw [n j hj]
    rw [e,and_assoc]
  rw [eq]
  exact h _ (lt_of_le_of_lt (card_insert_le i K) (by omega)) _

theorem nonempty_vary (h : Marginals S f 1) (nz : ∀ x∈S, f x≠0) (n : S.Nonempty) :
    ∃ i : I, 2 ≤ (letters S i).card := by
  by_contra! e
  obtain ⟨x,hx⟩ := n
  have g : S={x} := eq_singleton_iff_unique_mem.mpr ⟨hx,fun y hy => funext fun i =>
    card_le_one.mp (show (letters S i).card ≤ 1 by have := e i;omega) _ (mem_letters hy _) _
      (mem_letters hx _)⟩
  have a := h ∅ (by simp) x
  simp [pin,g] at a
  exact nz _ hx a

end
end Multislice
