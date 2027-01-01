import Article.Score

namespace Multislice
open Finset Equiv
open scoped Classical
noncomputable section
set_option maxHeartbeats 1180000
variable {I B P G : Type} [AddCommGroup G] [Fintype B] [Fintype P]
    {R K : Finset I} {S : Finset (Word I B)} {f : Word I B → G} {x : Word I B}
    {μ : P → ℕ} {a : P}

def entry (T : Finset (Word I B)) (f : Word I B → G) (U : Finset I) (g : I → ℕ)
    (z : Word I B) := ∑ y∈T with table U g y = table U g z, f y

omit [Fintype B] in
theorem entry_witness {T : Finset (Word I B)} {U : Finset I} {g : I → ℕ} {z}
    (e : entry T f U g z ≠ 0) : ∃ y∈T, entry T f U g y ≠ 0 := by
  unfold entry at *
  obtain ⟨y,hy⟩ := ne_empty_iff_nonempty.mp (show T.filter
    (fun y => table U g y=table U g z) ≠ ∅ from fun l => e (by rw [l,sum_empty]))
  obtain ⟨h,m⟩ := mem_filter.mp hy
  exact ⟨y,h,by rwa [m]⟩

theorem peel_one (A : Block R S f K) (hx : x∈S)
    (g : I → ℕ) (inj : Set.InjOn g K) (check : ZeroOn R S f g) :
    ZeroOn (R \ K) (pin S K x) f g := by
  let T := pin S K x
  let U := R \ K
  let bad := T.filter fun z => entry T f U g z ≠ 0
  let weight := score U K g x
  intro z
  change entry T f U g z = 0
  by_contra hn
  obtain ⟨z,hz,least⟩ := exists_min_image bad weight (by
    obtain ⟨y,p,h⟩ := entry_witness hn
    exact ⟨y,mem_filter.mpr ⟨p,h⟩⟩)
  obtain ⟨m,fail⟩ := mem_filter.mp hz
  let val := fun (σ : Perm K) (y : Word I B) =>
    if table R g (move σ y) = table R g z then f (move σ y) else 0
  have total : ∑ σ : Perm K, ∑ y∈T, val σ y = 0 := by
    have h := check z
    rw [sum_filter,A.factor_sum hx] at h
    exact h
  have slice (σ : Perm K) {w} (hw : w∈T) (e : table R g (move σ w) = table R g z) :
      ∑ y∈T, val σ y = twists σ (entry T f U g w) := by
    unfold entry twists
    rw [sum_filter,Finset.smul_sum]
    apply sum_congr rfl
    intro y hy
    have h := A.permute σ (mem_pin.mp hy).1
    unfold val;rw [←e,table_move_eq A.inc σ hy hw g,h.2]
    unfold U
    split <;> simp [twists]
  have cancel (σ : Perm K) (_ : σ ∈ univ) (ne : σ≠1) : (∑ y∈T, val σ y) = 0 := by
    by_cases h : ∃ w∈T, table R g (move σ w) = table R g z
    · obtain ⟨w,hw,e⟩ := h
      have lt : weight w < weight z := less A hx g inj ne hw m e
      have small : entry T f U g w = 0 := by
        by_contra n
        exact lt.not_ge (least _ (mem_filter.mpr ⟨hw,n⟩))
      rw [slice σ hw e,small,twists,smul_zero]
    push Not at h
    exact sum_eq_zero fun y hy => ite_eq_right (h y hy)
  rw [sum_eq_single_of_mem 1 (mem_univ _) cancel,slice 1 m (by rw [move_one]),twists,map_one,Units.val_one,
    one_smul] at total
  exact fail total

theorem peel_check (w : Checks R μ S f) (A : Block R S f K) (hx : x∈S)
    (len : K.card = μ a) : Checks (R \ K) (remove μ a) (pin S K x) f := by
  intro c bad
  obtain ⟨g,inj,eq,forbid⟩ := lift_forbidden A.inc len bad
  intro z
  have h := peel_one A hx g inj (w g forbid) z
  have l (y : Word I B) := table_agree (R:=R \ K) g c
    (fun i hi => eq i (mem_sdiff.mp hi).2) y
  simpa only [l] using h

theorem Valid.peel (w : Valid R μ S f) (A : Block R S f K) (hx : x∈S)
    (len : K.card = μ a) : Valid (R \ K) (remove μ a) (pin S K x) f := by
  refine ⟨peel_check w.check A hx len,?_,pin_const w.const _ _,fixed_cut w.fixed _ _,
    fun _ h => w.nz _ (mem_pin.mp h).1,⟨x,mem_pin.mpr ⟨hx,fun _ _ => rfl⟩⟩⟩
  rw [card_sdiff_of_subset A.inc,w.len,len,←remove_sum μ a,Nat.add_sub_cancel]

omit [Fintype B] in
theorem peel_optimal (opt : S.card=price μ) (A : Block R S f K) (hx : x∈S)
    (len : K.card = μ a) : (pin S K x).card = price (remove μ a) := by
  rw [A.count hx,len,←remove_cost μ a] at opt
  exact Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos _) opt

#print axioms Valid.peel
end
end Multislice
