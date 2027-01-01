import Article.Switch

namespace Multislice.Change
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1430000
variable {I B P G : Type} [Fintype P] [Fintype B] [AddCommGroup G]
    {R : Finset I} {S : Finset (Word I B)} {f : Word I B → G} {μ : P → ℕ}
    {a : P} {i j k l : I} {b c t : B} {x y : Word I B}
    (D : Change R μ S f a i b c)
local notation "U" => Other R S (μ a) i
local notation "L" => row S i b
local notation "N" => row S i c
local notation "T" => slice S i b
local notation "V" => slice S i c

def Maximal (x : Word I B) := x∈T ∧ ∀ y∈T, (D.marks y).card ≤ (D.marks x).card

theorem has_maximal : ∃ x, D.Maximal x := by
  obtain ⟨z,m,e⟩ := exists_max_image T (fun y => (D.marks y).card) (slice_nonempty.mpr D.old)
  exact ⟨z,m,e⟩

theorem test (hx : x∈T) (z : Word I B) (new : z i=c)
    (valid : ∀ j∈R, j≠i → z j∈N j) (out : ∀ j, j∉R → z j=x j)
    (old : ∀ j, j≠i → x j=z j ∨ j∈D.marks x) :
    z ∈ V ∨ ∃ y∈T, y≠x ∧ ∀ j, j≠i → y j=z j ∨ j∈D.marks y := by
  let d := fun j => (N j).erase (z j)
  obtain ⟨xs,xb⟩ := mem_slice.mp hx
  have small (j) (m : j∈R) (n : j≠i) : (d j).card < μ a-1 :=
    (card_erase_lt_of_mem (valid _ m n)).trans_le (D.H.bounds D.pivot D.new j)
  have avoid (j) (_ : j∈R) (n : j≠i) : x j∉d j := by
    intro h
    obtain ⟨ne,u⟩ := mem_erase.mp h
    obtain ⟨v,e⟩ := D.marked.mp ((old _ n).resolve_left ne)
    exact D.left_not v (e ▸ u)
  obtain ⟨y,m,ne,k,u⟩ := D.H.box D.pivot xs D.new (xb.trans_ne D.ne).symm d small avoid
  have e (j) (n : j≠i) (nz : y j≠z j) : j∈D.marks y := by
    by_cases h : j∈R
    · exact D.absent m h n (fun l => u _ h n (mem_erase.mpr ⟨nz,l⟩))
    exact (nz ((D.H.valid.const _ m _ xs _ h).trans (out _ h).symm)).elim
  rcases k with k|k
  · exact .inr ⟨y,mem_slice.mpr ⟨m,k.trans xb⟩,ne,fun j n => or_iff_not_imp_left.mpr (e j n)⟩
  have yv : y∈V := mem_slice.mpr ⟨m,k⟩
  have ye : y=z := by
    funext j
    by_cases n : j=i
    · rw [n,k,new]
    by_contra g
    obtain ⟨w,p⟩ := D.marked.mp (e j n g)
    exact D.left_not w (p ▸ mem_letters yv j)
  exact .inl (ye ▸ yv)

theorem maximal_target (h : D.Maximal x) : D.replace x ∈ V := by
  have old (j) (n : j≠i) : x j = D.replace x j ∨ j ∈ D.marks x :=
    or_iff_not_imp_right.mpr fun l => (D.away n l).symm
  rcases D.test h.1 (D.replace x) (D.replaced x) (fun _ => D.valid_target h.1)
    (fun _ => D.outside) old with m|⟨y,hy,ne,k⟩
  · exact m
  have sub : D.marks x ⊆ D.marks y := by
    intro j a
    have v := (D.marked.mp a).1
    have u := k j (mem_erase.mp (mem_filter.mp v).1).1
    rw [D.onMark a] at u
    exact u.resolve_left fun p => D.right_not v (p ▸ mem_letters hy j)
  have eq := eq_of_subset_of_card_le sub (h.2 _ hy)
  apply (ne _).elim
  funext j
  by_cases n : j=i
  · rw [n,(mem_slice.mp hy).2,(mem_slice.mp h.1).2]
  by_cases a : j∈D.marks x
  · exact (D.marked.mp (eq ▸ a : j∈D.marks y)).2.trans (D.marked.mp a).2.symm
  exact ((k _ n).resolve_right (by rwa [←eq])).trans (D.away n a)

#print axioms maximal_target

end
end Multislice.Change
