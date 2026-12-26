import SS3.OrderTwo
import SS3.Model

open Set Journal.Weights
open scoped Pointwise

namespace SS3

variable {G : Type*} [AddCommGroup G] [Finite G]

/-- If `z` is the unique point of `S` outside the `X`-core and belongs to the `J`-core,
the nonzero pairs in `X × J` inject into the part of `S` outside the `J`-core. -/
theorem partialMass_ge_mul_of_unique_partial (S : Set G) (X J : AddSubgroup G)
    {z : G} (hz : S \ core X S = {z}) (hj : z ∈ core J S) :
    (Nat.card X - 1) * (Nat.card J - 1) ≤ partialMass S J := by
  classical
  have hzX : z ∉ core X S := ((hz.symm ▸ mem_singleton z) : z ∈ S \ core X S).2
  have hfull {a : G} (ha : a ∈ S) (hne : a ≠ z) : a ∈ core X S := by
    by_contra hn
    have hp : a ∈ S \ core X S := ⟨ha, hn⟩
    rw [hz] at hp
    exact hne (mem_singleton_iff.1 hp)
  have hhole {x : G} (hx : x ∈ X) (hx0 : x ≠ 0) : z + x ∉ S := by
    intro hs
    exact hzX ((mem_periods.1 (le_periods_core X S hx) z).1 (hfull hs (by simpa using hx0)))
  have hcommon {a : G} (haX : a ∈ X) (haJ : a ∈ J) : a = 0 := by
    by_contra hne
    exact hhole haX hne (hj a haJ)
  let A : Set G := (X : Set G) \ {0}
  let B : Set G := (J : Set G) \ {0}
  let f : G × G → G := fun p => z + p.2 + p.1
  have hsub : f '' (A ×ˢ B) ⊆ S \ core J S := by
    rintro _ ⟨⟨x, j⟩, ⟨⟨hx, hx0⟩, ⟨hj', hj0⟩⟩, rfl⟩
    have hcore : z + j ∈ core X S := hfull (hj j hj') (by simpa using hj0)
    refine ⟨hcore x hx, fun hc => hhole hx hx0 ?_⟩
    have hshift : z + j + x + -j ∈ S := hc (-j) (J.neg_mem hj')
    rwa [add_right_comm z j x, add_assoc (z + x), add_neg_cancel, add_zero] at hshift
  have hinj : Set.InjOn f (A ×ˢ B) := by
    rintro ⟨x, j⟩ ⟨⟨hx, _⟩, ⟨hj', _⟩⟩ ⟨y, k⟩ ⟨⟨hy, _⟩, ⟨hk, _⟩⟩ heq
    change z + j + x = z + k + y at heq
    have hadd : j + x = k + y := add_left_cancel (by simpa only [add_assoc] using heq)
    have hdiff : x - y = k - j := (sub_eq_sub_iff_add_eq_add).2 ((add_comm x j).trans hadd)
    have hJdiff : x - y ∈ J := hdiff.symm ▸ J.sub_mem hk hj'
    have hxy : x = y := sub_eq_zero.mp (hcommon (X.sub_mem hx hy) hJdiff)
    subst y
    exact Prod.ext rfl (add_right_cancel hadd)
  have hcard (H : AddSubgroup G) : ((H : Set G) \ {0}).ncard = Nat.card H - 1 :=
    Set.ncard_sdiff_singleton_of_mem H.zero_mem
  calc
    (Nat.card X - 1) * (Nat.card J - 1) = (A ×ˢ B).ncard := by
      rw [Set.ncard_prod, hcard X, hcard J]
    _ = (f '' (A ×ˢ B)).ncard := hinj.ncard_image.symm
    _ ≤ partialMass S J := Set.ncard_le_ncard hsub

variable {E : Type*} [Finite E]

theorem Bad.partial_ge_two {M : Matroid E} {W : E → Set G} (hb : Bad M W)
    {X : AddSubgroup G} (hX : Actual M W X) : 2 ≤ partialMass (sums M W) X := by
  let S := sums M W
  have hthree := hb.order_ge_three hX
  have hpos : 0 < partialMass S X := partialMass_pos S X hb.aper (by omega)
  by_contra hn
  change ¬ 2 ≤ partialMass S X at hn
  have hone : partialMass S X = 1 := by omega
  obtain ⟨z, hz⟩ := (partialMass_eq_one_iff S X).1 hone
  have hzS : z ∈ S := ((hz.symm ▸ mem_singleton z) : z ∈ S \ core X S).1
  obtain ⟨J, hJ, hzJ⟩ := every_sum_covered hb hzS
  have hlower : 2 * (Nat.card J - 1) ≤ partialMass S J :=
    (Nat.mul_le_mul_right (Nat.card J - 1) (show 2 ≤ Nat.card X - 1 by omega)).trans
      (partialMass_ge_mul_of_unique_partial S X J hz hzJ)
  have hupper : partialMass S J + 3 ≤ 2 * Nat.card J := hb.partial_bound hJ
  omega

end SS3
