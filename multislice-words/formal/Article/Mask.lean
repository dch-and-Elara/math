import Article.Tail

namespace Multislice
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 850000
variable {I B G : Type} [AddCommGroup G]
    {R K : Finset I} {S : Finset (Word I B)} {f : Word I B → G} {d : ℕ}
    {x y u : Word I B}

def mask (K : Finset I) (x y : Word I B) := K.filter fun i => y i≠x i
def cell (S : Finset (Word I B)) (K : Finset I) (x : Word I B) (z : Finset I) :=
  S.filter fun y => mask K x y=z

@[simp] theorem mem_mask {i : I} : i ∈ mask K x y ↔ i∈K ∧ y i≠x i := mem_filter
@[simp] theorem mem_cell {z : Finset I} : y∈cell S K x z ↔ y∈S ∧ mask K x y=z := mem_filter
@[simp] theorem cell_zero (S : Finset (Word I B)) (K : Finset I) (x : Word I B) :
    cell S K x ∅ = pin S K x := by
  ext y
  simp only [mem_cell,mem_pin,Finset.eq_empty_iff_forall_notMem,mem_mask,not_and,not_not]

theorem cell_pin (w : Tail R S f d) (hx : x∈S) (hu : u∈S) (K : Finset I) :
    cell S K x (mask K x u) = pin S K u := by
  ext y
  rw [mem_cell,mem_pin]
  refine and_congr_right fun a => ?_
  constructor
  · intro t i hi
    have h : (y i ≠ x i) ↔ (u i ≠ x i) := by
      simpa only [mem_mask,hi,true_and] using (show i∈mask K x y ↔ i∈mask K x u by rw [t])
    by_cases e : y i=x i
    · exact e.trans (not_ne_iff.mp (mt h.mpr (not_not.mpr e))).symm
    exact w.third hx a hu i e (h.mp e)
  intro v
  ext i
  by_cases g : i∈K
  · simp [g,v _ g]
  simp [g]

theorem erase_cell (S : Finset (Word I B)) (x : Word I B)
    {i : I} (_hi : i∈K) {T : Finset I} (n : i∉T) :
    cell S (K.erase i) x T = cell S K x T ∪ cell S K x (insert i T) := by
  have key (y : Word I B) : mask (K.erase i) x y = (mask K x y).erase i := by
    ext j;simp [and_assoc]
  ext y
  simp only [mem_cell,mem_union,key,←and_or_left]
  apply and_congr_right;intro _
  constructor
  · intro g
    by_cases b : i∈mask K x y
    · exact .inr (by rw [←g,insert_erase b])
    exact .inl ((erase_eq_of_notMem b).symm.trans g)
  rintro (a|a)
  · rw [a,erase_eq_of_notMem n]
  rw [a,erase_insert n]

theorem cell_sum (w : Tail R S f d) (hx : x∈S)
    (l : K.card < d) (z : Finset I) : ∑ y ∈ cell S K x z, f y = 0 := by
  rcases (cell S K x z).eq_empty_or_nonempty with e|⟨u,hu⟩
  · rw [e,sum_empty]
  obtain ⟨p,rfl⟩ := mem_cell.mp hu
  rw [cell_pin w hx p]
  exact w.van _ l _

theorem cell_flip (w : Tail R S f d) (hx : x∈S)
    (l : K.card=d) {i} (hi : i∈K) {T : Finset I} (n : i∉T) :
    ∑ y ∈ cell S K x (insert i T), f y = -(∑ y ∈ cell S K x T, f y) := by
  have e := cell_sum (K:=K.erase i) w hx (l ▸ card_erase_lt_of_mem hi) T
  have a : Disjoint (cell S K x T) (cell S K x (insert i T)) := by
    rw [disjoint_left]
    intro y b c
    have f := (mem_cell.mp b).2.symm.trans (mem_cell.mp c).2
    exact n ((congrArg (fun z => i∈z) f).mpr (mem_insert_self _ _))
  rw [erase_cell S x hi n,sum_union a] at e
  exact eq_neg_of_add_eq_zero_right e

theorem cell_sign (w : Tail R S f d) (hx : x∈S)
    (l : K.card=d) {z : Finset I} (s : z⊆K) :
    ∑ y ∈ cell S K x z, f y = ((-1:ℤ)^z.card) • (∑ y ∈ pin S K x, f y) := by
  induction z using Finset.induction_on with
  | empty => simp
  | @insert i T n ih =>
    rw [cell_flip w hx l (s (mem_insert_self _ _)) n,ih (fun j e => s (mem_insert_of_mem e)),
      card_insert_of_notMem n,pow_succ,mul_neg_one,neg_smul]

end
end Multislice
