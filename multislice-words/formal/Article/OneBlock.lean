import Article.PivotBlock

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

include D in
theorem no_product (hk : k∈U) (hl : l∈U) (ne : l≠k)
    (cart : ∀ u∈L k, ∀ v∈L l, ∃ y∈S, y k=u ∧ y l=v) : False := by
  have big := D.H.big
  have size : 1 < (L k).card := by unfold row;rw [D.full_size hk];omega
  obtain ⟨u,hu,v,hv,n⟩ := one_lt_card.mp size
  have a := (active_info hk).2.2
  have g := (active_info hl).2.2
  have property (w) (m : w ∈ L k) : D.right l ∉ row S k w l := by
    obtain ⟨t,h,e⟩ := D.H.hole a (row_sub _ _ _ _ m) g ne
    have miss : t∉L l := by
      intro p
      obtain ⟨y,hy,r,s⟩ := cart w m t p
      have b : t∈row S k w l := mem_image.mpr ⟨y,mem_slice.mpr ⟨hy,r⟩,s⟩
      rw [e] at b
      exact notMem_erase _ _ b
    have r : t=D.right l := not_ne_iff.mp fun d => miss (by
      rw [(D.old_hole hl).2];exact mem_erase.mpr ⟨d,h⟩)
    rw [e,r];simp
  exact n (D.H.no_rectangle a g ne (D.old_hole hl).1 (row_sub _ _ _ _ hu) (row_sub _ _ _ _ hv)
    (property _ hu) (property _ hv))

include D in
theorem no_two {A J : Finset I} (X : Block (R.erase i) T f A)
    (Y : Block (R.erase i) T f J) (ak : k∈A) (jl : l∈J)
    (hk : k∈U) (hl : l∈U) : A=J := by
  have n := slice_nonempty.mpr D.old
  by_contra e
  have out : l∉A := fun u => e (X.unique n Y u jl)
  have ne : l≠k := fun r => out (r.symm ▸ ak)
  apply D.no_product hk hl ne
  intro u hu v hv
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
  have w : v ∈ letters (pin T A x) l := by rw [X.alphabet hx out];exact hv
  obtain ⟨y,hy,eq⟩ := mem_image.mp w
  exact ⟨y,(mem_slice.mp (mem_pin.mp hy).1).1,(mem_pin.mp hy).2 _ ak,eq⟩

theorem one_mark (h : D.Maximal x) (mk : k∈D.marks x)
    {A : Finset I} (X : Block (R.erase i) T f A) (ak : k∈A)
    (same : ∀ l∈A, D.left l=D.left k) : ∀ l∈D.marks x,l=k := by
  intro l ml
  obtain ⟨J,Y,jl,_,_⟩ := D.pivot_block h ml
  have e := D.no_two X Y ak jl (D.marked.mp mk).1 (D.marked.mp ml).1
  have la : l∈A := e.symm ▸ jl
  exact X.distinct h.1 la ak (((D.marked.mp ml).2.trans (same _ la)).trans (D.marked.mp mk).2.symm)

include D in
theorem single_block : Block (R.erase i) T f U := by
  obtain ⟨x,h⟩ := D.has_maximal
  obtain ⟨k,mk⟩ := D.marked_pos h
  obtain ⟨A,X,ak,sub,same⟩ := D.pivot_block h mk
  have one : (D.marks x).card=1 := card_eq_one.mpr
    ⟨k,eq_singleton_iff_unique_mem.mpr ⟨mk,D.one_mark h mk X ak same⟩⟩
  have rev : U ⊆ A := by
    intro l hl
    obtain ⟨y,hy,e⟩ := mem_image.mp (D.left_mem hl)
    have m := (D.marked (x:=y)).mpr ⟨hl,e⟩
    have inp : D.left k ∈ A.image y := by rw [X.fills hy ak];exact D.left_mem (sub ak)
    obtain ⟨j,hj,t⟩ := mem_image.mp inp
    have mj := (D.marked (x:=y)).mpr ⟨sub hj,t.trans (same j hj).symm⟩
    have z := (h.2 _ hy).trans one.le
    exact (card_le_one.mp z j mj l m) ▸ hj
  exact Finset.Subset.antisymm sub rev ▸ X

#print axioms single_block

end
end Multislice.Change
