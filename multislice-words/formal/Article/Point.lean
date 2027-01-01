import Article.GroupCounts

namespace Multislice
open Finset Equiv
open scoped Classical
noncomputable section
set_option maxHeartbeats 920000
variable {I B P G : Type} [Fintype I] [Fintype P] [AddCommGroup G]
    {R K : Finset I} {a : P} {μ : P → ℕ} {ν : B → ℕ}

def dot (x : Word I B) (c : G) (y : Word I B) := if y=x then c else 0
def array (S : Finset (Word I B)) (f : Word I B → G) := ∑ x∈S, dot x (f x)

theorem array_eval (S : Finset (Word I B)) (f : Word I B → G) (x) :
    array S f x = if x ∈ S then f x else 0 := by
  simp [array,dot,Finset.sum_apply]

theorem reconstruct [Fintype B] (f : Word I B → G) : array (supp f) f = f := by
  funext x
  rw [array_eval];simp;exact Eq.symm

omit [Fintype I] in
theorem singleton_filling [Nonempty (I → P)] (h : ∀ p, μ p ≤ 1) (l : R.card=size μ) :
    ∃ b : I → P, Fills R μ b := by
  let K := univ.filter (fun p => μ p=1)
  have e : size μ = K.card := by
    rw [size,show K = _ from rfl,card_filter]
    refine sum_congr rfl fun i _ => ?_
    have := h i
    split <;> omega
  let D : R ≃ K := Fintype.equivOfCardEq (by simp only [Fintype.card_coe,l,e])
  let b := fun i => if hi : i∈R then (D ⟨i,hi⟩).val else Classical.arbitrary (I → P) i
  refine ⟨b,fun p => ?_⟩
  by_cases m : p∈K
  · obtain ⟨⟨i,u⟩,eq⟩ := D.surjective ⟨p,m⟩
    rw [(mem_filter.mp m).2,card_eq_one]
    refine ⟨i,?_⟩
    ext j
    rw [mem_filter,mem_singleton]
    constructor
    · rintro ⟨n,v⟩
      have z : D ⟨j,n⟩ = D ⟨i,u⟩ := by
        rw [eq];exact Subtype.ext (by simpa only [b,dite_eq_left n] using v)
      exact congrArg Subtype.val (D.injective z)
    rintro rfl; exact ⟨u,by simp [b,u,eq]⟩
  have t : μ p = 0 := by
    have n : μ p≠1 := fun e => m (mem_filter.mpr ⟨mem_univ _,e⟩)
    have := h p
    omega
  rw [t,card_eq_zero]
  apply eq_empty_iff_forall_notMem.mpr
  intro i u
  obtain ⟨a,q⟩ := mem_filter.mp u
  rw [←q] at m
  exact m (by simp only [b,dite_eq_left a];exact (D _).property)

theorem dot_mem [Nonempty (I → P)] (h : ∀ p, μ p ≤ 1) (l : R.card = size μ)
    (x : Word I B) (g : content univ x = ν) (c : G) :
    dot x c ∈ localCode R G μ ν := by
  obtain ⟨b,e⟩ := singleton_filling h l
  have k : price μ=1 := prod_eq_one fun p _ => by
    have z : μ p=0 ∨ μ p=1 := by have := h p;omega
    rcases z with z|z <;> simp [z]
  have s : Subsingleton (young (label R b)) :=
    (Fintype.card_le_one_iff_subsingleton).mp (by rw [label_count e,k])
  refine AddSubgroup.subset_closure ⟨b,x,c,e,g,?_⟩
  funext y
  rw [alt,sum_eq_single_of_mem 1 (mem_univ _) (fun i _ ne => (ne (s.elim i 1)).elim)]
  simp [twists,dot]

theorem dot_op (K : Finset I) (x : Word I B) (c : G) :
    altOp K (dot x c) = ∑ σ : Perm K, dot (move σ x) (twists σ c) := by
  funext y
  rw [apply_op,Finset.sum_apply]
  refine sum_congr rfl fun σ _ => ?_
  rw [twist_embed]
  simp only [dot,cancel_move]
  split <;> simp [twists]

end
end Multislice
