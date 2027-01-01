import Article.Mask

namespace Multislice
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 940000

variable {I B G : Type} [AddCommGroup G] {R : Finset I}
    {S : Finset (Word I B)} {f : Word I B → G} {d : ℕ}

/-- A Boolean cube indexed by the subsets of K. Its coordinates are actual
positions and w z is the whole original word, including frozen positions. -/
structure Cube (R : Finset I) (S : Finset (Word I B)) (f : Word I B → G) (d : ℕ) where
  tail : Tail R S f d
  K : Finset I
  inside : K ⊆ R
  card : K.card = d
  w : Finset I → Word I B
  mem : ∀ z, z ⊆ K → w z ∈ S
  index : ∀ z, z ⊆ K → mask K (w ∅) (w z)=z
  onto : ∀ x∈S, ∃ z ⊆ K, w z=x
  sign : ∀ z, z ⊆ K → f (w z) = ((-1:ℤ)^z.card) • f (w ∅)

theorem Tail.cube (t : Tail R S f d) : Nonempty (Cube R S f d) := by
  obtain ⟨K,x,sub,e,hx,ne⟩ := t.observe
  have all (z : Finset I) (s : z ⊆ K) : ∃ y∈S, mask K x y=z := by
    have m := cell_sign t hx e s
    have n (i : ℕ) : ((-1:ℤ)^i) • (∑ y ∈ pin S K x, f y) ≠ 0 := by
      induction i with
      | zero => simpa
      | succ i ih => simpa [pow_succ]
    rcases (cell S K x z).eq_empty_or_nonempty with a|⟨y,hy⟩
    · rw [a,sum_empty] at m;exact (n _ m.symm).elim
    exact ⟨y,mem_cell.mp hy⟩
  have range : S.image (mask K x) = K.powerset := by
    ext z
    rw [mem_image,mem_powerset]
    exact ⟨fun ⟨_,_,p⟩ => p ▸ filter_subset _ _,all _⟩
  have inj : Set.InjOn (mask K x) S := card_image_iff.mp (by rw [range,card_powerset,e,t.card])
  let W := fun z => if k : z⊆K then (all z k).choose else x
  have good (z) (s : z⊆K) : W z∈S ∧ mask K x (W z)=z := by
    rw [show W z = _ from dite_eq_left s]
    exact (all z s).choose_spec
  have empty : W ∅ = x :=
    inj (good _ (empty_subset _)).1 hx ((good _ (empty_subset _)).2.trans (by ext;simp))
  have single (z) (s : z⊆K) : cell S K x z = {W z} := by
    apply eq_singleton_iff_unique_mem.mpr
    exact ⟨mem_cell.mpr (good z s),fun y hy =>
      inj (mem_cell.mp hy).1 (good _ s).1 ((mem_cell.mp hy).2.trans (good _ s).2.symm)⟩
  refine ⟨t,K,sub,e,W,fun z s => (good z s).1,fun z s => by rw [empty,(good z s).2],?_,?_⟩
  · intro y hy
    have m : mask K x y ⊆ K := filter_subset _ _
    exact ⟨_,m,inj (good _ m).1 hy (good _ m).2⟩
  intro z s
  have h := cell_sign t hx e s
  rwa [single _ s,sum_singleton,←cell_zero,single _ (empty_subset _),sum_singleton] at h

namespace Cube
variable (C : Cube R S f d)

theorem start : C.w ∅ ∈ S := C.mem _ (empty_subset _)
theorem injective {z u} (h : z⊆C.K) (k : u⊆C.K) (e : C.w z=C.w u) : z=u :=
  (C.index z h).symm.trans ((congrArg _ e).trans (C.index u k))

theorem letters2 {i} (z u : Finset I) (a : z⊆C.K) (b : u⊆C.K) :
    C.w z i = C.w u i ↔ (C.w z i=C.w ∅ i ↔ C.w u i=C.w ∅ i) := by
  refine ⟨fun e => by rw [e],fun e => ?_⟩
  by_cases k : C.w z i=C.w ∅ i
  · exact k.trans (e.mp k).symm
  exact C.tail.third C.start (C.mem _ a) (C.mem _ b) i k (mt e.mpr k)

theorem projection {z} (a : z⊆C.K) {i} (hi : i∈C.K) :
    C.w z i≠C.w ∅ i ↔ i∈z := by
  exact (show C.w z i≠C.w ∅ i ↔ i∈mask C.K (C.w ∅) (C.w z) from by simp [hi]).trans (by rw [C.index z a])

end Cube
end
end Multislice
