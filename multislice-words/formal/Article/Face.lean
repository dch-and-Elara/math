import Article.Cube

namespace Multislice
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1250000
variable {I B G : Type} [AddCommGroup G]
    {R : Finset I} {S : Finset (Word I B)} {f : Word I B → G} {d : ℕ}

theorem cell_pair (S : Finset (Word I B)) (x : Word I B) (g : Word I B → G)
    {K : Finset I} {i} (hi : i∈K) {z : Finset I} (n : i∉z) :
    ∑ y ∈ cell S (K.erase i) x z, g y =
      (∑ y ∈ cell S K x z, g y) + ∑ y ∈ cell S K x (insert i z), g y := by
  rw [erase_cell S x hi n,sum_union]
  rw [disjoint_left]
  intro y a b
  have e := (mem_cell.mp a).2.symm.trans (mem_cell.mp b).2
  exact n ((congrArg (fun u => i∈u) e).mpr (mem_insert_self _ _))

namespace Cube
variable (C : Cube R S f d)

theorem singleton {z} (s : z ⊆ C.K) :
    cell S C.K (C.w ∅) z = {C.w z} := by
  apply eq_singleton_iff_unique_mem.mpr
  refine ⟨mem_cell.mpr ⟨C.mem _ s,C.index _ s⟩,fun y hy => ?_⟩
  obtain ⟨ys,g⟩ := mem_cell.mp hy
  obtain ⟨t,l,rfl⟩ := C.onto _ ys
  rw [C.index _ l] at g
  rw [g]

theorem face_sum (i : I) {p q : I} (hp : p∈C.K) (hq : q∈C.K) (ne : p≠q)
    {z} (s : z⊆C.K) (a : p∉z) (b : q∉z) :
    let g := fun y : Word I B => if y i=C.w ∅ i then f y else 0
    g (C.w z) + g (C.w (insert p z)) +
      (g (C.w (insert q z)) + g (C.w (insert p (insert q z)))) = 0 := by
  intro g
  let H := (C.K.erase p).erase q
  have qin : q ∈ C.K.erase p := mem_erase.mpr ⟨ne.symm,hq⟩
  have small : (insert i H).card < d := by
    have k := card_insert_le i H
    have v : H.card+1=(C.K.erase p).card := card_erase_add_one qin
    have l := card_erase_add_one hp
    have t := C.card
    omega
  have hs : z ⊆ H := fun j hj => mem_erase.mpr
    ⟨fun e => b (e ▸ hj),mem_erase.mpr ⟨fun e => a (e ▸ hj),s hj⟩⟩
  have c : C.w z ∈ cell S H (C.w ∅) z := by
    apply mem_cell.mpr
    refine ⟨C.mem _ s,?_⟩
    ext t
    have u : H ⊆ C.K := (erase_subset _ _).trans (erase_subset _ _)
    rw [mem_mask]
    exact ⟨fun v => (C.projection s (u v.1)).mp v.2,fun v =>
      ⟨hs v,(C.projection s (u (hs v))).mpr v⟩⟩
  have e : (∑ y ∈ cell S H (C.w ∅) z, g y) = 0 := by
    have ko := mem_cell.mp c
    have j := cell_pin C.tail C.start ko.1 H
    rw [ko.2] at j
    rw [j]
    unfold g
    rw [←Finset.sum_filter]
    rw [pin,filter_filter]
    let t := Function.update (C.w z) i (C.w ∅ i)
    by_cases k : i∈H ∧ C.w z i≠C.w ∅ i
    · rw [sum_eq_zero]
      intro y hy
      obtain ⟨_,r,yb⟩ := mem_filter.mp hy
      exact (k.2 ((r i k.1).symm.trans yb)).elim
    have Eq : S.filter (fun y => (∀ j ∈ H, y j=C.w z j) ∧ y i=C.w ∅ i) = pin S (insert i H) t := by
      have f (j) (h : j∈H) : t j=C.w z j := by
        by_cases v : j=i
        · subst j;rw [show t i=_ from Function.update_self _ _ _];exact (not_not.mp (fun e => k ⟨h,e⟩)).symm
        exact Function.update_of_ne v _ _
      ext y
      simp only [mem_filter,mem_pin,forall_mem_insert,show t i=C.w ∅ i from Function.update_self _ _ _]
      exact and_congr_right fun _ => by
        rw [and_comm];exact and_congr_right fun _ =>
          forall_congr' fun j => forall_congr' fun h => by rw [f j h]
    rw [Eq]
    exact C.tail.van _ small _
  rw [cell_pair S _ g qin b,cell_pair S _ g hp a,cell_pair S _ g hp (by simp [ne,a]),
    C.singleton s,C.singleton (insert_subset hp s),C.singleton (insert_subset hq s),
    C.singleton (insert_subset hp (insert_subset hq s))] at e
  simpa only [sum_singleton] using e

end Cube
end
end Multislice
