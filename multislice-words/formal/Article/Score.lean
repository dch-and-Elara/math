import Article.ExtendColors

namespace Multislice
open Finset Equiv
open scoped Classical
noncomputable section
set_option maxHeartbeats 910000
variable {I B G : Type} [AddCommGroup G]
    {R K : Finset I} {S : Finset (Word I B)} {f : Word I B → G} {x y z : Word I B}

theorem table_move (inc : K ⊆ R) (σ : Perm K) (a : y∈pin S K x)
    (g : I → ℕ) (l : ℕ) (b : B) :
    table R g (move σ y) l b = table (R \ K) g y l b + table K g (move σ x) l b := by
  unfold table
  rw [←sum_sdiff inc]
  exact congrArg₂ (· + ·)
    (sum_congr rfl fun i hi => by rw [move_out σ _ (mem_sdiff.mp hi).2])
    (sum_congr rfl fun i hi => by rw [same_move a σ hi])

theorem table_move_eq (inc : K ⊆ R) (σ : Perm K) (a : y∈pin S K x) (e : z∈pin S K x)
    (g : I → ℕ) :
    table R g (move σ y) = table R g (move σ z) ↔ table (R \ K) g y = table (R \ K) g z := by
  simp only [funext_iff,table_move inc σ a g,table_move inc σ e g,add_left_inj]

def penalty (K : Finset I) (g : I → ℕ) (x : Word I B) (j : ℕ) (b : B) :=
  if ∃ i∈K, g i=j ∧ x i=b then 0 else 1

def score (R K : Finset I) (g : I → ℕ) (x y : Word I B) :=
  ∑ i∈R, penalty K g x (g i) (y i)

theorem score_move (inc : K ⊆ R) (σ : Perm K) (a : y∈pin S K x)
    (g : I → ℕ) :
    score R K g x (move σ y) = score (R \ K) K g x y + score K K g x (move σ x) := by
  unfold score
  rw [←sum_sdiff inc]
  exact congrArg₂ (· + ·)
    (sum_congr rfl fun i hi => by rw [move_out σ _ (mem_sdiff.mp hi).2])
    (sum_congr rfl fun i hi => by rw [same_move a σ hi])

theorem block_zero (K : Finset I) (g : I → ℕ) (x : Word I B) : score K K g x x = 0 :=
  sum_eq_zero fun i hi => ite_eq_left ⟨i,hi,rfl,rfl⟩

theorem block_pos (A : Block R S f K) (hx : x∈S)
    (g : I → ℕ) (inj : Set.InjOn g K) {σ : Perm K} (ne : σ≠1) :
    0 < score K K g x (move σ x) := by
  by_contra! h
  apply ne
  apply A.block_unique hx
  intro i hi
  have v := (sum_eq_zero_iff_of_nonneg (s:=K) (f:=fun j => penalty K g x (g j) (move σ x j))
    (fun _ _ => Nat.zero_le _)).mp (Nat.eq_zero_of_le_zero h) i hi
  rw [move_one]
  unfold penalty at v
  split at v
  next h =>
    obtain ⟨j,hj,e,t⟩ := h
    rw [inj hj hi e] at t;exact t.symm
  omega

theorem less [Fintype B] (A : Block R S f K) (hx : x∈S)
    (g : I → ℕ) (inj : Set.InjOn g K) {σ : Perm K} (ne : σ≠1)
    (a : y∈pin S K x) (e : z∈pin S K x) (eq : table R g (move σ y) = table R g z) :
    score (R \ K) K g x y < score (R \ K) K g x z := by
  have m : score R K g x (move σ y) = score R K g x z := table_eq_sum eq (penalty K g x)
  have h := score_move A.inc (1:Perm K) e g
  rw [move_one,move_one,block_zero,add_zero] at h
  rw [score_move A.inc σ a,h] at m
  have r := block_pos A hx g inj ne
  omega

end
end Multislice
