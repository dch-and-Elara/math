import Article.Stage

namespace Multislice
open Finset Equiv
open scoped Classical
noncomputable section
set_option maxHeartbeats 980000
variable {I B G : Type} [AddCommGroup G] {R K L : Finset I}
    {S : Finset (Word I B)} {f : Word I B → G} {i j : I}

theorem sw_table (R : Finset I) (c : I → ℕ) (x : Word I B) (hi : i∈R) (hj : j∈R)
    (h : c i=c j) : table R c (sw x i j) = table R c x := by
  funext t b
  have k : ∀ u, c (swap i j u) = c u := swap_mem h
  have e := (swap i j).sum_comp R (fun u => if c u=t ∧ x u=b then 1 else 0)
    (by
      intro r g
      by_contra e
      exact g (swap_apply_of_ne_of_ne (by rintro rfl;exact e hi) (by rintro rfl;exact e hj)))
  simp only [k] at e
  exact e

theorem swap_check {c : I → ℕ} (hi : i∈R) (hj : j∈R) (eq : c i=c j)
    (e : Exchange S f i j) : ZeroOn R S f c := by
  intro x
  apply sum_involution (fun y _ => sw y i j)
  · intro y hy;rw [(e _ (mem_filter.mp hy).1).2.2,add_neg_cancel]
  · intro y hy _ a
    exact (e _ (mem_filter.mp hy).1).1
      ((congrFun a i).symm.trans (sw_left _ _ _))
  · intro y hy
    obtain ⟨a,b⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨(e _ a).2.1,(sw_table _ _ _ hi hj eq).trans b⟩
  intro y _;ext l;simp [sw]

theorem Exchange.keep (h : Exchange S f i j) (a : i∉K) (b : j∉K) (x) :
    Exchange (pin S K x) f i j := by
  intro y hy
  obtain ⟨t,c⟩ := mem_pin.mp hy
  obtain ⟨u,v,w⟩ := h _ t
  refine ⟨u,mem_pin.mpr ⟨v,fun k hk => ?_⟩,w⟩
  have ne : k≠i := fun e => a (e ▸ hk)
  have nd : k≠j := fun e => b (e ▸ hk)
  exact (sw_out y ne nd).trans (c _ hk)

theorem untouched {U : Finset I} (A : Block U S f L) (inc : L⊆R) (dis : Disjoint L K)
    (x : Word I B) : Narrow (R \ K) (L.card-1) (pin S K x) f := by
  intro c h
  have m (t) (ht : t∈L) : t ∈ R \ K := mem_sdiff.mpr ⟨inc ht,disjoint_left.mp dis ht⟩
  have sub : L.image c ⊆ range (L.card-1) := by
    intro s hs
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hs
    exact mem_range.mpr (h _ (m _ ht))
  have n : (L.image c).card < L.card := by
    have g := card_le_card sub
    rw [card_range] at g
    have := card_pos.mpr A.ne
    omega
  obtain ⟨i,hi,j,hj,ne,k⟩ := exists_ne_map_eq_of_card_image_lt n
  exact swap_check (m _ hi) (m _ hj) k ((A.flip i hi j hj ne).keep
    (disjoint_left.mp dis hi) (disjoint_left.mp dis hj) x)

theorem block_lift {a : ℕ} (_hi : i∈R) (ne : S.Nonempty)
    (all : ∀ b∈letters S i, Block (R.erase i) (slice S i b) f K)
    (len : K.card=a) (up : ∀ j∈R, (letters S j).card ≤ a) :
    Block R S f K := by
  obtain ⟨x,hx⟩ := ne
  have h := all _ (mem_letters hx i)
  have sub := h.inc.trans (erase_subset _ _)
  refine ⟨sub,h.ne,fun j hj => ?_,?_⟩
  · exact le_antisymm ((up j (sub hj)).trans len.ge)
      ((h.full j hj).ge.trans (card_le_card (letters_mono (slice_sub _ _ _) _)))
  intro j hj k hk n y hy
  have e := (all _ (mem_letters hy i)).flip j hj k hk n y (mem_slice.mpr ⟨hy,rfl⟩)
  exact ⟨e.1,(mem_slice.mp e.2.1).1,e.2.2⟩

end
end Multislice
