import Tower.NormWitness
import Descent.GlobalOddRows

namespace Seven.Tower.Norm
open Seven.Descent
noncomputable section

/-- A shared decoder for the squareclasses of the quartic étale algebra.
Injectivity is needed only on masks of the indicated width. -/
structure Decoder (C : Type) [AddCommGroup C] where
  width : ℕ
  read : ℕ → C
  zero : read 0 = 0
  xor : ∀ x y, read (x ^^^ y) = read x + read y
  inj : Set.InjOn read {n | n < 2^width}

namespace Decoder
variable {C : Type} [AddCommGroup C] (d : Decoder C)

def subgroup : AddSubgroup C where
  carrier := {c | ∃ n < 2^d.width, d.read n = c}
  zero_mem' := ⟨0,by positivity,d.zero⟩
  add_mem' := by
    rintro _ _ ⟨m,hm,rfl⟩ ⟨n,hn,rfl⟩
    exact ⟨m ^^^ n,Nat.xor_lt_two_pow hm hn,d.xor _ _⟩
  neg_mem' := by
    rintro _ ⟨n,hn,rfl⟩
    have h := d.xor n n
    rw [Nat.xor_self,d.zero] at h
    exact ⟨n,hn,eq_neg_of_add_eq_zero_left h.symm⟩

def mask (c : d.subgroup) : ℕ := c.property.choose

theorem mask_lt (c : d.subgroup) : d.mask c < 2^d.width := c.property.choose_spec.1

theorem read_mask (c : d.subgroup) : d.read (d.mask c) = c.val := c.property.choose_spec.2

theorem mask_inj : Function.Injective d.mask := by
  intro a b h
  apply Subtype.ext
  rw [← d.read_mask a,← d.read_mask b,h]

theorem mask_xor (a b : d.subgroup) : d.mask (a+b) = d.mask a ^^^ d.mask b := by
  apply d.inj (d.mask_lt _) (Nat.xor_lt_two_pow (d.mask_lt _) (d.mask_lt _))
  rw [d.xor,d.read_mask,d.read_mask,d.read_mask]
  rfl

end Decoder

/-- Generator evaluations and the independent bound from local doubling. -/
structure RowPoints {A C : Type} [AddCommGroup A] [AddCommGroup C]
    (d : Decoder C) (k : A →+ C) (xs : List ℕ) : Prop where
  width : ∀ x ∈ xs, x < 2^d.width
  eval : ∀ x ∈ xs, ∃ a, k a = d.read x
  finite : (twice A).range.index ≠ 0
  bound : (twice A).range.index ≤ (spanOf xs).length

namespace RowPoints
variable {A C : Type} [AddCommGroup A] [AddCommGroup C]
  {d : Decoder C} {k : A →+ C} {xs : List ℕ} (h : RowPoints d k xs)

theorem of_volume (width : ∀ x ∈ xs, x < 2^d.width)
    (eval : ∀ x ∈ xs, ∃ a, k a = d.read x)
    [Finite (twice A).ker] (w : ℝ) (pos : 0 < w)
    (volume : ((twice A).range.index : ℝ) * w^2 = Nat.card (twice A).ker)
    (bound : (Nat.card (twice A).ker : ℝ) ≤ (spanOf xs).length * w^2) :
    RowPoints d k xs := by
  refine ⟨width,eval,?_,?_⟩
  · intro e
    rw [e,Nat.cast_zero,zero_mul] at volume
    exact (Nat.card_pos (α := (twice A).ker)).ne' (by exact_mod_cast volume.symm)
  exact_mod_cast (mul_le_mul_iff_left₀ (pow_pos pos 2)).mp (volume.le.trans bound)

include h in
theorem range_read (two : ∀ c : C, c+c = 0) :
    Set.range (fun n : {n // n ∈ spanOf xs} => d.read n.val) = k.range := by
  let W := {n // n ∈ spanOf xs}
  have mem (n : W) : d.read n.val ∈ k.range := by
    let I := k.range.toSubgroup
    exact Global.contained_span I (fun x => Multiplicative.ofAdd (d.read x))
      d.zero d.xor xs (fun x hx => by
        obtain ⟨a,ha⟩ := h.eval x hx
        exact ⟨a,ha⟩) n.val n.property
  let f (n : W) : k.range := ⟨d.read n.val,mem n⟩
  have lt (n : W) : n.val < 2^d.width :=
    Global.extend_bound h.width (s := [0]) (by simp) n.val n.property
  have fi : Function.Injective f := fun a b e =>
    Subtype.ext (d.inj (lt a) (lt b) (congrArg Subtype.val e))
  have le : (twice A).range ≤ k.ker := by
    rintro _ ⟨a,rfl⟩
    rw [AddMonoidHom.mem_ker]
    simpa [twice,two_smul,map_add] using two (k a)
  let _ : (twice A).range.FiniteIndex := ⟨h.finite⟩
  let _ : k.ker.FiniteIndex := AddSubgroup.finiteIndex_of_le le
  let _ : Finite k.range := Nat.finite_of_card_ne_zero
    (AddSubgroup.index_ker k ▸ AddSubgroup.FiniteIndex.index_ne_zero (H := k.ker))
  have hc : Nat.card W = (spanOf xs).length := by
    have e : W ≃ ↥(spanOf xs).toFinset :=
      Equiv.subtypeEquivRight fun _ => List.mem_toFinset.symm
    rw [Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_coe,
      List.toFinset_card_of_nodup (spanLaw _).nodup]
  have surj := (Nat.bijective_iff_injective_and_card f).mpr
    ⟨fi,(Nat.card_le_card_of_injective f fi).antisymm (by
      rw [hc,← AddSubgroup.index_ker]
      exact (AddSubgroup.index_antitone le).trans h.bound)⟩
  ext c
  constructor
  · rintro ⟨n,rfl⟩
    exact mem n
  · intro hc
    obtain ⟨n,hn⟩ := surj.2 ⟨c,hc⟩
    exact ⟨n,congrArg Subtype.val hn⟩

include h in
theorem range_le (two : ∀ c : C, c+c = 0) : k.range ≤ d.subgroup := by
  intro c hc
  have hm : c ∈ Set.range (fun n : {n // n ∈ spanOf xs} => d.read n.val) :=
    h.range_read two ▸ hc
  obtain ⟨n,rfl⟩ := hm
  exact ⟨n,Global.extend_bound h.width (s := [0]) (by simp) n.val n.property,rfl⟩

include h in
theorem witnesses (two : ∀ c : C, c+c = 0) :
    Witnesses (k.codRestrict d.subgroup fun a => h.range_le two ⟨a,rfl⟩) d.mask xs := by
  refine ⟨?_,h.finite,h.bound⟩
  intro n hn
  obtain ⟨a,ha⟩ := h.eval n hn
  refine ⟨a,d.inj (d.mask_lt _) (h.width n hn) ?_⟩
  rw [d.read_mask]
  exact ha

end RowPoints

theorem Local.tested_of_coordinates (L : Local) (r : Row) (E : Geometric L.q)
    {C : Type} [AddCommGroup C] (d : Decoder C) (two : ∀ c : C, c+c = 0)
    (k : L.A →+ C) (l : L.B →+ C) (compare : ∀ x y, k x = l y ↔ E.coincide x y)
    (left : RowPoints d k r.left) (right : RowPoints d l r.right) : L.Tested r :=
  L.tested_of_witnesses r E _ _ d.mask d.mask_inj d.mask_xor
    (fun x y => Subtype.ext_iff.trans (compare x y)) (left.witnesses two) (right.witnesses two)

end
#print axioms Local.tested_of_coordinates
end Seven.Tower.Norm
