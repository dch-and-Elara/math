import Article.TwoSwap

namespace Multislice
open Finset Equiv
open scoped Classical
noncomputable section
set_option maxHeartbeats 900000
variable {I B G : Type} [AddCommGroup G] {R K L : Finset I} {S : Finset (Word I B)}
    {f : Word I B → G}

/-- An alternating factor on a set of positions. In particular each
transposition permutes the whole support and negates coefficients. -/
structure Block (R : Finset I) (S : Finset (Word I B)) (f : Word I B → G) (K : Finset I) : Prop where
  inc : K ⊆ R
  ne : K.Nonempty
  full : ∀ i∈K, (letters S i).card = K.card
  flip : ∀ i∈K, ∀ j∈K, i≠j → Exchange S f i j

namespace Block
variable (A : Block R S f K) {x y : Word I B} {i j : I}
include A

theorem distinct (hx : x∈S) : Set.InjOn x K :=
  fun i hi j hj e => by_contra fun ne => (A.flip i hi j hj ne x hx).1 e

theorem fills (hx : x∈S) (hi : i∈K) : K.image x = letters S i := by
  apply eq_of_subset_of_card_le
  · intro b hb
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
    by_cases n : i=j
    · rw [←n];exact mem_letters hx _
    exact mem_image.mpr ⟨_,(A.flip i hi j hj n x hx).2.1,sw_left _ _ _⟩
  rw [A.full i hi,card_image_iff.mpr (A.distinct hx)]

theorem common (hx : x∈S) (hi : i∈K) (hj : j∈K) : letters S i = letters S j :=
  (A.fills hx hi).symm.trans (A.fills hx hj)

theorem interior (hi : i∈K) (w : Witness S i j) : j ∈ K := by
  obtain ⟨x,hx,h,hs⟩ := w
  have a : x i ∈ K.image (sw x i j) := by rw [A.fills hs hi];exact mem_letters hx _
  obtain ⟨l,hl,e⟩ := mem_image.mp a
  by_cases b : l=j
  · exact b ▸ hl
  have c : l≠i := fun z => h (by subst l;rw [sw_left] at e;exact e.symm)
  rw [sw_out _ c b] at e
  exact (c (A.distinct hx hl hi e)).elim

theorem unique (n : S.Nonempty) (D : Block R S f L) (hi : i∈K) (hl : i∈L) : K=L := by
  obtain ⟨x,hx⟩ := n
  have sub : K ⊆ L := by
    intro j hj
    by_cases e : i=j
    · exact e ▸ hl
    have k := A.flip i hi j hj e x hx
    exact D.interior hl ⟨x,hx,k.1,k.2.1⟩
  exact eq_of_subset_of_card_le sub ((D.full _ hl).symm.trans (A.full _ hi)).le

theorem row_uniform (hi : i∈K) : Balanced S i := by
  intro b hb c hc
  by_cases e : b=c
  · rw [e]
  let loc (x : Word I B) (d : B) := K.filter fun l => x l = d
  have one (x) (hx : x∈S) (d) (hd : d∈letters S i) : (loc x d).card=1 := by
    rw [←A.fills hx hi] at hd
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hd
    exact card_eq_one.mpr ⟨a,eq_singleton_iff_unique_mem.mpr
      ⟨mem_filter.mpr ⟨ha,rfl⟩,fun l m => A.distinct hx (mem_filter.mp m).1 ha (mem_filter.mp m).2⟩⟩
  have E (d) (hd : d∈letters S i) : K.card * (slice S i d).card = S.card := by
    have same (j) (hj : j∈K) : (slice S i d).card = (slice S j d).card := by
      by_cases u : i=j
      · rw [u]
      have g (i j) (n : i≠j) (h : Exchange S f i j) (x) (hx : x∈slice S i d) :
          sw x i j ∈ slice S j d :=
        mem_slice.mpr ⟨(h _ (mem_slice.mp hx).1).2.1,(sw_right _ _ _).trans (mem_slice.mp hx).2⟩
      have invol (x : Word I B) (i j) : sw (sw x i j) j i = x := by
        ext t;simp [sw,swap_comm j i]
      exact card_bij' (fun x _ => sw x i j) (fun x _ => sw x j i)
        (g i j u (A.flip i hi j hj u)) (g j i (Ne.symm u) (A.flip j hj i hi (Ne.symm u)))
        (fun x _ => invol _ _ _) (fun x _ => invol _ _ _)
    calc
      _ = ∑ j ∈ K, (slice S j d).card := by
        rw [←smul_eq_mul,←sum_const]
        exact sum_congr rfl same
      _ = ∑ x ∈ S, (loc x d).card := by
        have z {α : Type} (s : Finset α) (r : α → Prop) [DecidablePred r] :
            (s.filter r).card = ∑ x ∈ s, if r x then 1 else 0 := by simp
        simp only [slice,loc,z]
        rw [sum_comm]
      _ = _ := by rw [sum_congr rfl (fun x h => one x h d hd)];simp
  exact Nat.eq_of_mul_eq_mul_left (card_pos.mpr A.ne) ((E b hb).trans (E c hc).symm)

end Block
end
end Multislice
