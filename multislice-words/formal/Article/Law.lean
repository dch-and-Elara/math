import Article.AltOp

namespace Multislice
open Finset
open scoped Classical symmDiff
noncomputable section
set_option maxHeartbeats 1010000
variable {I B G : Type} [AddCommGroup G]
    {R K : Finset I} {S : Finset (Word I B)} {f : Word I B → G} {d : ℕ}

/-- The independent definition used in the converse. No marginal, parity-check,
or membership hypothesis occurs here. Constant positions have empty form. -/
structure Law (R K : Finset I) (w : Finset I → Word I B) (L : I → Finset I) (c : G) : Prop where
  sub : ∀ i, L i ⊆ K
  outside : ∀ i, i∉R → L i=∅
  reads : ∀ i, ∀ z ⊆ K, ∀ u ⊆ K, w z i=w u i ↔ bit (L i) z=bit (L i) u
  single : c+c ≠ 0 → ∀ i, (L i).card ≤ 1
  fixed : ∀ z ⊆ K, content R (w z) = content R (w ∅)

structure Pattern (R : Finset I) (S : Finset (Word I B)) (f : Word I B → G) (d : ℕ) where
  K : Finset I
  inside : K ⊆ R
  card : K.card=d
  w : Finset I → Word I B
  L : I → Finset I
  law : Law R K w L (f (w ∅))
  basis : ∀ p∈K, ∃ i∈R, L i={p}
  support : S=K.powerset.image w
  sign : ∀ z ⊆ K, f (w z) = ((-1:ℤ)^z.card) • f (w ∅)
  nz : f (w ∅) ≠ 0

def Cube.pattern (C : Cube R S f d) : Pattern R S f d where
  K := C.K
  inside := C.inside
  card := C.card
  w := C.w
  L := C.form
  law := by
    refine ⟨fun _ => filter_subset _ _,?_,fun i _ h _ l => C.equal_bit i h l,
      fun n i => C.one_form i n,fun z e => C.tail.fixed _ (C.mem _ e) _ C.start⟩
    intro i h
    apply eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨k,n⟩ := mem_filter.mp hp
    exact n (C.tail.const _ (C.mem _ (singleton_subset_iff.mpr k)) _ C.start _ h)
  basis p hp := ⟨p,C.inside hp,C.projection_form hp⟩
  support := by
    ext x
    rw [mem_image]
    constructor
    · intro h; obtain ⟨z,a,e⟩ := C.onto _ h;exact ⟨z,mem_powerset.mpr a,e⟩
    rintro ⟨z,a,rfl⟩
    exact C.mem _ (mem_powerset.mp a)
  sign := C.sign
  nz := C.nonzero

theorem bit_single {p : I} {z : Finset I} : bit {p} z = if p∈z then 1 else 0 := by
  unfold bit
  by_cases h : p∈z <;> simp [h]

theorem Pattern.inj (A : Pattern R S f d) :
    Set.InjOn A.w A.K.powerset := by
  intro z hz u hu e
  have p := mem_powerset.mp hz
  have q := mem_powerset.mp hu
  ext i
  by_cases h : i∈A.K
  · obtain ⟨j,_,v⟩ := A.basis i h
    have r := (A.law.reads j _ p _ q).mp (congrFun e j)
    rw [v,bit_single,bit_single] at r
    split_ifs at r <;> simp_all
  exact iff_of_false (mt (fun a => p a) h) (mt (fun a => q a) h)

theorem Pattern.weight (A : Pattern R S f d) : S.card=2^d := by
  rw [A.support,card_image_iff.mpr A.inj,card_powerset,A.card]

end
end Multislice
