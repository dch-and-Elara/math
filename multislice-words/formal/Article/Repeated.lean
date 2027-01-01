import Article.Transversal

namespace Multislice
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1420000
variable {I B P G : Type} [Fintype I] [Fintype P] [Fintype B] [AddCommGroup G]
    {R K L : Finset I} {S : Finset (Word I B)} {f : Word I B → G} {μ : P → ℕ}
    {a : P} {i : I} {b c : B}

namespace Stage
variable (H : Stage R μ S f a) (hi : Full R S (μ a) i)
    (hb : b∈letters S i) {T : Finset (Finset I)}
    (fam : Family (R.erase i) (slice S i b) f (μ a) T)
    (card : T.card = number (shorten μ a) (μ a))

include H fam in
omit [Fintype I] in
theorem pin_small (hit : ∀ A∈T, ∃ t∈A,t∈K) {x} (hx : x∈slice S i b)
    (j) (hj : j∈R \ K) (ne : j≠i) :
    (letters (slice (pin S K x) i (x i)) j).card < μ a := by
  obtain ⟨r,n⟩ := mem_sdiff.mp hj
  rw [pin_slice,(mem_slice.mp hx).2]
  have l : (letters (slice S i b) j).card ≤ μ a :=
    (card_le_card (letters_mono (slice_sub S i b) j)).trans (H.limit r)
  rcases l.eq_or_lt with e|e
  · obtain ⟨A,t,m⟩ := fam.cover _ (mem_erase.mpr ⟨ne,r⟩) e
    exact (pin_shrinks (fam.blocks _ t).1 hx m n (hit A t)).trans_eq (fam.blocks _ t).2
  exact (card_le_card (letters_mono (pin_sub _ _ _) _)).trans_lt e

include H hi hb fam card in
theorem shared (hc : c∈letters S i) (v : Block (R.erase i) (slice S i c) f L)
    (len : L.card=μ a) : L∈T := by
  by_contra n
  have ex (A : T) : ∃ t∈A.val, t∉L := by
    by_contra! g
    have e := eq_of_subset_of_card_le g (len.trans (fam.blocks _ A.property).2.symm).le
    exact n (e ▸ A.property)
  choose p h k using ex
  let K := T.attach.image p
  have bound : K.card ≤ number (shorten μ a) (μ a) :=
    card_image_le.trans (by rw [card_attach,card])
  have cross (A) (hA : A∈T) : ∃ t∈A, t∈K :=
    ⟨_,h ⟨A,hA⟩,mem_image_of_mem p (mem_attach _ _)⟩
  have out : i∉K := by
    intro e
    obtain ⟨A,_,q⟩ := mem_image.mp e
    exact (mem_erase.mp ((fam.blocks _ A.property).1.inc (h A))).1 q
  have dis : Disjoint L K := by
    apply disjoint_right.mpr
    intro t m
    obtain ⟨A,_,rfl⟩ := mem_image.mp m
    exact k A
  obtain ⟨x,hx⟩ := slice_nonempty.mpr hb
  have small := H.pin_small fam cross hx
  have d : c≠x i := by
    intro eq
    rw [eq,(mem_slice.mp hx).2] at v
    obtain ⟨j,hj⟩ := v.ne
    have nj : j∈R.erase i := v.inc hj
    obtain ⟨A,ha,u⟩ := fam.cover _ nj ((v.full j hj).trans len)
    exact n ((v.unique (slice_nonempty.mpr hb) (fam.blocks _ ha).1 hj u).symm ▸ ha)
  have z := (mem_slice.mp hx).1
  apply visible_slice (H.pinned bound x) (pin_const H.valid.const K x)
    (letters_mono (pin_sub _ _ _) _) hi.2 (mem_sdiff.mpr ⟨hi.1,out⟩)
    (mem_pin.mpr ⟨z,fun _ _ => rfl⟩) (H.valid.nz x z) small hc d
  rw [pin_slice,←len]
  exact untouched v (v.inc.trans (erase_subset _ _)) dis x

include H in
theorem repeated (n : 0 < number (shorten μ a) (μ a)) :
    ∃ K, Block R S f K ∧ K.card=μ a := by
  obtain ⟨i,hi⟩ := H.pivot
  obtain ⟨x,hx⟩ := H.valid.ne
  have hb := mem_letters hx i
  obtain ⟨T,fam,card⟩ := (H.next hi hb).fam _ H.big
  obtain ⟨K,hK⟩ := card_pos.mp (card.trans_gt n)
  have len := (fam.blocks K hK).2
  refine ⟨K,block_lift hi.1 H.valid.ne ?_ len (fun _ u => H.limit u),len⟩
  intro c hc
  obtain ⟨V,g,e⟩ := (H.next hi hc).fam _ H.big
  have sub : V ⊆ T := fun L l => H.shared hi hb fam card hc (g.blocks _ l).1 (g.blocks _ l).2
  have eq := eq_of_subset_of_card_le sub (card.trans e.symm).le
  exact (g.blocks K (eq.symm ▸ hK)).1

end Stage
end
end Multislice
