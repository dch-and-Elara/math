import Article.Lists

namespace Multislice
open Finset Equiv
open scoped Classical symmDiff
noncomputable section
set_option maxHeartbeats 1280000
variable {I B P G : Type} [Fintype I] [Fintype B] [Fintype P] [AddCommGroup G]
    {R K L : Finset I} {S T : Finset (Word I B)} {f : Word I B → G}
    {μ : P → ℕ} {ν : B → ℕ} {a : P} {x y : Word I B}
    {i j : I} {d : ℕ}

def active (R : Finset I) (S : Finset (Word I B)) :=
  R.filter fun i => (letters S i).card=2

def Sep (S : Finset (Word I B)) (i j : I) :=
  ∃ x∈S, ∃ y∈S, x i=y i ∧ x j≠y j

def Rich (R : Finset I) (S : Finset (Word I B)) (d : ℕ) :=
  ∃ U ⊆ active R S, d < U.card ∧ ∀ i∈U, ∀ j∈U, i≠j → Sep S i j

def ones (μ : P → ℕ) := number μ 1

omit [Fintype B] [Fintype I] in
theorem small_counts (sm : ∀ a, μ a≤2) :
    size μ = 2 * twos μ + ones μ ∧ budget μ 1 = twos μ + ones μ := by
  have c : budget μ 1=twos μ + ones μ := by
    unfold twos ones number budget
    rw [card_filter,card_filter,←sum_add_distrib]
    apply sum_congr rfl
    intro t _
    have := sm t
    split_ifs <;> omega
  have t := two_budget sm
  exact ⟨by omega,c⟩

omit [Fintype B] [Fintype I] in
theorem remove_tail (big : 3 ≤ μ a) :
    twos (remove μ a)=twos μ ∧ ones (remove μ a)=ones μ := by
  have v := parts_remove μ a (n:=2) (by decide)
  have w := parts_remove μ a (n:=1) (by decide)
  rw [ite_eq_right (by omega : μ a ≠ 2),zero_add] at v
  rw [ite_eq_right (by omega : μ a ≠ 1),zero_add] at w
  exact ⟨v.symm,w.symm⟩

omit [Fintype B] in
theorem active_grow (inc : K ⊆ R) (g : 3 ≤ K.card) (k : FixedOn T K x)
    (hx : x∈T) (inj : Set.InjOn x K) :
    active R (grow K T) = active (R \ K) T := by
  ext i
  rw [active,active,mem_filter,mem_filter,mem_sdiff]
  by_cases p : i∈K
  · rw [grow_in k hx p,card_image_iff.mpr inj]
    simp [p,inc p,show K.card≠2 by omega]
  rw [grow_out K T p];simp [p]

omit [Fintype B] in
theorem sep_grow (T : Finset (Word I B)) (hi : i∉K) (hj : j∉K) :
    Sep (grow K T) i j ↔ Sep T i j := by
  constructor
  · rintro ⟨x,hx,y,hy,a,b⟩
    obtain ⟨σ,z,m,rfl⟩ := grow_mem.mp hx
    obtain ⟨τ,w,r,rfl⟩ := grow_mem.mp hy
    rw [move_out _ _ hi,move_out _ _ hi] at a
    rw [move_out _ _ hj,move_out _ _ hj] at b
    exact ⟨_,m,_,r,a,b⟩
  rintro ⟨x,hx,y,hy,a,b⟩
  exact ⟨x,grow_mem.mpr ⟨1,x,hx,move_one x⟩,y,grow_mem.mpr ⟨1,y,hy,move_one y⟩,a,b⟩

omit [Fintype B] in
theorem rich_grow (inc : K⊆R) (g : 3 ≤ K.card) (k : FixedOn T K x)
    (hx : x∈T) (inj : Set.InjOn x K) :
    Rich R (grow K T) d ↔ Rich (R \ K) T d := by
  unfold Rich
  rw [active_grow inc g k hx inj]
  refine exists_congr fun A => and_congr_right fun sub =>
    and_congr_right fun _ => forall_congr' fun i => forall_congr' fun hi =>
      forall_congr' fun j => forall_congr' fun hj => forall_congr' fun _ => ?_
  exact sep_grow T (mem_sdiff.mp (mem_filter.mp (sub hi)).1).2
    (mem_sdiff.mp (mem_filter.mp (sub hj)).1).2

omit [Fintype B] in
theorem grow_blocks (A : Block R S f K) (hx : x∈S) (g : 3 ≤ K.card) :
    active R S=active (R \ K) (pin S K x) ∧
    (Rich R S d ↔ Rich (R \ K) (pin S K x) d) := by
  have k : FixedOn (pin S K x) K x := fun _ m => (mem_pin.mp m).2
  have h : x ∈ pin S K x := mem_pin.mpr ⟨hx,fun _ _ => rfl⟩
  have u := active_grow A.inc g k h (A.distinct hx)
  have v := rich_grow (d:=d) A.inc g k h (A.distinct hx)
  rw [←factor_support A hx] at u v
  exact ⟨u,v⟩

end
end Multislice
