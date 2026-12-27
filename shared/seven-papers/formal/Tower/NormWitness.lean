import Tower.NormLocal

namespace Seven.Tower.Norm
open Seven.Descent
noncomputable section

/-- Only individual generators need witnesses. The upper bound uses
doubling on one point group and contains no norm or intersection. -/
structure Witnesses {A C : Type} [AddCommGroup A] [AddCommGroup C]
    (k : A →+ C) (mask : C → ℕ) (xs : List ℕ) : Prop where
  occurs : ∀ v ∈ xs, ∃ x, mask (k x) = v
  finite : (twice A).range.index ≠ 0
  bound : (twice A).range.index ≤ (spanOf xs).length

namespace Witnesses
variable {A C : Type} [AddCommGroup A] [AddCommGroup C] {k : A →+ C}
    {mask : C → ℕ} {xs : List ℕ}

theorem from_volume (occurs : ∀ v ∈ xs, ∃ x, mask (k x) = v)
    [Finite (twice A).ker] (w : ℝ) (pos : 0 < w)
    (volume : ((twice A).range.index : ℝ) * w^2 = Nat.card (twice A).ker)
    (bound : (Nat.card (twice A).ker : ℝ) ≤ (spanOf xs).length * w^2) :
    Witnesses k mask xs := by
  refine ⟨occurs,?_,?_⟩
  · intro e
    rw [e,Nat.cast_zero,zero_mul] at volume
    exact (Nat.card_pos (α := (twice A).ker)).ne' (by exact_mod_cast volume.symm)
  have h := (mul_le_mul_iff_left₀ (pow_pos pos 2)).mp (volume.le.trans bound)
  exact_mod_cast h

theorem image (W : Witnesses k mask xs) (inj : Function.Injective mask)
    (xor : ∀ x y, mask (x+y) = mask x ^^^ mask y) :
    Set.image mask k.range = {t | t ∈ spanOf xs} := by
  have z : mask 0 = 0 := by simpa using xor 0 0
  let I := Set.image mask k.range
  have closed (x y : ℕ) (hx : x ∈ I) (hy : y ∈ I) : x ^^^ y ∈ I := by
    obtain ⟨a,ha,rfl⟩ := hx
    obtain ⟨b,hb,rfl⟩ := hy
    exact ⟨a+b,k.range.add_mem ha hb,xor _ _⟩
  have contains (s t : List ℕ) (hs : ∀ x ∈ s, x ∈ I) (ht : ∀ x ∈ t, x ∈ I) :
      ∀ x ∈ t.foldl extendSpan s, x ∈ I := by
    induction t generalizing s with
    | nil => exact hs
    | cons a t ih =>
      apply ih (extendSpan s a) _ (fun x hx => ht _ (List.mem_cons_of_mem _ hx))
      intro x hx
      unfold extendSpan at hx
      split at hx
      · exact hs _ hx
      rcases List.mem_append.mp hx with h|h
      · exact hs _ h
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h
      exact closed _ _ (ht _ (List.mem_cons_self ..)) (hs _ hy)
  have sub : {t | t ∈ spanOf xs} ⊆ I := by
    intro t ht
    apply contains [0] xs _ _ t ht
    · intro x hx
      obtain rfl := List.mem_singleton.mp hx
      exact ⟨0,k.range.zero_mem,z⟩
    · intro x hx
      obtain ⟨a,rfl⟩ := W.occurs _ hx
      exact ⟨k a,⟨a,rfl⟩,rfl⟩
  have le : (twice A).range ≤ k.ker := by
    rintro _ ⟨a,rfl⟩
    rw [AddMonoidHom.mem_ker]
    apply inj
    simp [twice,two_smul,xor,z]
  have : (twice A).range.FiniteIndex := ⟨W.finite⟩
  have hp : k.ker.index ≠ 0 := by
    intro e
    have h := AddSubgroup.relIndex_mul_index le
    rw [e,mul_zero] at h
    exact W.finite h.symm
  rw [AddSubgroup.index_ker] at hp
  have fin : Finite k.range := Nat.finite_of_card_ne_zero hp
  have hf : (k.range : Set C).Finite := Set.toFinite _
  refine (Set.eq_of_subset_of_ncard_le sub ?_ (hf.image mask)).symm
  have he : {t | t ∈ spanOf xs} = ((spanOf xs).toFinset : Set ℕ) := by ext; simp
  unfold I
  rw [Set.ncard_image_of_injective _ inj,← Nat.card_coe_set_eq,he,
    Set.ncard_coe_finset,List.toFinset_card_of_nodup (spanLaw xs).nodup]
  change Nat.card k.range ≤ _
  rw [← AddSubgroup.index_ker]
  exact (AddSubgroup.index_antitone le).trans W.bound

end Witnesses

theorem Local.tested_of_witnesses (L : Local) (r : Row) (E : Geometric L.q)
    {C : Type} [AddCommGroup C] (k : L.A →+ C) (l : L.B →+ C)
    (mask : C → ℕ) (inj : Function.Injective mask)
    (xor : ∀ x y, mask (x+y) = mask x ^^^ mask y)
    (compare : ∀ x y, k x = l y ↔ E.coincide x y)
    (left : Witnesses k mask r.left) (right : Witnesses l mask r.right) : L.Tested r :=
  ⟨E,C,_,k,l,mask,inj,compare,left.image inj xor,right.image inj xor⟩

end
#print axioms Witnesses.from_volume
#print axioms Local.tested_of_witnesses
end Seven.Tower.Norm
