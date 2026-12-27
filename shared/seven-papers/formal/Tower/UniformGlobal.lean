import Tower.UniformRows

namespace Seven.Tower.Uniform
open Seven.Descent Seven.Descent.Global Seven.Tower.LocalGlobal
noncomputable section

variable {a : Side} {n : ℕ} {ps : List ℕ} {v : Index n → ℕ}

def OldLocal (U : (p : ℕ) → Subgroup (Fibre a p)) (ps : List ℕ) (x : Class a) : Prop :=
  ∀ p, p = 0 ∨ p ∈ ps → localize a p x ∈ U p

def NewLocal {N : Index n → Type*} [∀ i, CommGroup (N i)]
    (ρ : ∀ i, Class a →* N i) (U : ∀ i, Subgroup (N i)) (x : Class a) : Prop :=
  ∀ i, ρ i x ∈ U i

variable {H G : Type} [AddCommGroup H] [AddCommGroup G]
    {L : PlaceQ → Type*} [∀ q, AddCommGroup (L q)]
    {loc : ∀ q, G →+ L q} {δ : H →+ G}

/-- The root-algebra identification and localization comparison of odd
degree descent. Good reduction is used outside the specified support. -/
structure UniformDescent (a : Side) (d : ℤ) (v : Index n → ℕ)
    (N : Index n → Type) [∀ i, CommGroup (N i)]
    (loc : ∀ q, G →+ L q) (δ : H →+ G) where
  rootKernel : H ≃ RootKernel a
  oldImage : (p : ℕ) → Subgroup (Fibre a p)
  newLoc : ∀ i, Class a →* N i
  newImage : ∀ i, Subgroup (N i)
  compareOld : ∀ (q : PlaceQ) (x : H), (q.val = 0 ∨ q.val ∈ ps) →
    (loc q (δ x) = 0 ↔ localize a q.val (rootKernel x).val.2 ∈ oldImage q.val)
  compareNew : ∀ i (hp : (v i).Prime) (x : H), loc ⟨v i,.inr hp⟩ (δ x) = 0 ↔
    newLoc i (rootKernel x).val.2 ∈ newImage i
  good : ∀ p (hp : p.Prime), ¬p ∣ 2*3*11*71*d.natAbs →
    ∀ x : H, loc ⟨p,.inr hp⟩ (δ x) = 0 ↔ Unramified p (rootKernel x).val.2

namespace UniformDescent
variable {d : ℤ} {N : Index n → Type} [∀ i, CommGroup (N i)]
  (A : UniformDescent (ps := ps) a d v N loc δ)

def toClass : H ≃ Class a := A.rootKernel.trans (project a)

lemma local_iff (hs : Valid ps) (b : Batch ps v)
    (away : ∀ p, p.Prime → p ∉ ps → (∀ i, p ≠ v i) → ¬p ∣ 2*3*11*71*d.natAbs)
    (x : H) :
    x ∈ selmer loc δ ↔ Extended ps v (A.toClass x) ∧
      OldLocal A.oldImage ps (A.toClass x) ∧ NewLocal A.newLoc A.newImage (A.toClass x) := by
  rw [selmer_iff]
  constructor
  · intro h
    refine ⟨fun p hp hp' hn => ?_,fun p hp => ?_,fun i => ?_⟩
    · exact (A.good p hp (away p hp hp' hn) x).mp (h _)
    · have prime : p = 0 ∨ p.Prime := hp.imp_right (fun hm => rational_prime (hs.subset p hm))
      exact (A.compareOld ⟨p,prime⟩ x hp).mp (h _)
    · exact (A.compareNew i (b.prime i) x).mp (h _)
  · rintro ⟨outside,old,new⟩ ⟨p,hp⟩
    by_cases ho : p = 0 ∨ p ∈ ps
    · exact (A.compareOld ⟨p,hp⟩ x ho).mpr (old p ho)
    by_cases hn : ∃ i, p = v i
    · obtain ⟨i,rfl⟩ := hn
      exact (A.compareNew i (b.prime i) x).mpr (new i)
    have prime := hp.resolve_left (fun e => ho (.inl e))
    have fresh : p ∉ ps := fun e => ho (.inr e)
    have none : ∀ i, p ≠ v i := fun i e => hn ⟨i,e⟩
    exact (A.good p prime (away p prime fresh none) x).mpr (outside p prime fresh none)

def solutions {X : Type} (hs : Valid ps) (b : Batch ps v)
    (away : ∀ p, p.Prime → p ∉ ps → (∀ i, p ≠ v i) → ¬p ∣ 2*3*11*71*d.natAbs)
    (space : X ≃ {x : Class a // Extended ps v x}) :
    selmer loc δ ≃ {x : X // OldLocal A.oldImage ps (space x).val ∧
      NewLocal A.newLoc A.newImage (space x).val} := by
  let S (x : Class a) := OldLocal A.oldImage ps x ∧ NewLocal A.newLoc A.newImage x
  let g : selmer loc δ ≃ {x : Class a // Extended ps v x ∧ S x} :=
    A.toClass.subtypeEquiv (A.local_iff hs b away)
  let h : {x : Class a // Extended ps v x ∧ S x} ≃
      {x : {x : Class a // Extended ps v x} // S x.val} :=
    ⟨fun x => ⟨⟨x.val,x.property.1⟩,x.property.2⟩,
      fun x => ⟨x.val.val,x.val.property,x.property⟩,fun _ => rfl,fun _ => rfl⟩
  exact g.trans (h.trans (Equiv.subtypeEquivOfSubtype space).symm)

end UniformDescent

lemma support_product (τ : ℤ) (d : ℤ) (hτ : ∀ p, p.Prime → p ∉ ps → ¬p ∣ 2*3*11*71*τ.natAbs)
    (hd : d.natAbs = τ.natAbs * ∏ i, v i) :
    ∀ p, p.Prime → p ∉ ps → (∀ i, p ≠ v i) →
      (∀ i, (v i).Prime) → ¬p ∣ 2*3*11*71*d.natAbs := by
  intro p hp hps hn prime divides
  rw [hd,← mul_assoc,hp.dvd_mul] at divides
  rcases divides with h | h
  · exact hτ p hp hps h
  · classical
    have none (t : Finset (Index n)) : ¬p ∣ ∏ i ∈ t, v i := by
      induction t using Finset.induction_on with
      | empty => simpa using hp.ne_one
      | @insert i t hi ih =>
        rw [Finset.prod_insert hi, hp.dvd_mul, not_or]
        exact ⟨fun e => hn i ((Nat.dvd_prime (prime i)).mp e |>.resolve_left hp.ne_one), ih⟩
    exact none Finset.univ h

/-- Old localizations really are unchanged when the images of the
rational columns agree and the two twist images coincide at that place. -/
lemma old_J (U V : (p : ℕ) → Subgroup (Fibre .J p))
    (same : ∀ p, p = 0 ∨ p ∈ ps → U p = V p)
    (rat_same : ∀ p, p = 0 ∨ p ∈ ps → ∀ i,
      localize .J p (rat .J (v i)) = localize .J p (rat .J 797))
    (y : Old .J ps) (x : Bits n) :
    OldLocal U ps (y.val * jr v x) ↔
      OldLocal V ps (y.val * useBit (rat .J 797) (full x)) := by
  apply forall_congr'
  intro p
  apply imp_congr_right
  intro hp
  rw [same p hp,map_mul,map_mul,map_use]
  rw [show localize .J p (jr v x) =
      useBit (localize .J p (rat .J 797)) (full x) from see_rat _ v x (rat_same p hp)]

lemma old_B {g : Index n → O .B} (U V : (p : ℕ) → Subgroup (Fibre .B p))
    (same : ∀ p, p = 0 ∨ p ∈ ps → U p = V p)
    (rat_same : ∀ p, p = 0 ∨ p ∈ ps → ∀ i,
      localize .B p (rat .B (v i)) = localize .B p (rat .B 797))
    (z : Bool → Class .B)
    (gen_same : ∀ p, p = 0 ∨ p ∈ ps → ∀ i,
      localize .B p (image (g i)) = localize .B p (z i.2))
    (y : Old .B ps) (b : Bool) (x : Bits n) :
    OldLocal U ps (y.val * br v g (fun _ => b) x) ↔
      OldLocal V ps (y.val * useBit (z false) (total x false) * useBit (z true) (total x true)) := by
  apply forall_congr'
  intro p
  apply imp_congr_right
  intro hp
  have hr := see_rat (localize .B p) v (fun _ => b) (rat_same p hp)
  rw [full_const,use_zero] at hr
  have hg := see_gamma (localize .B p) g x z (gen_same p hp)
  simp only [same p hp,br,map_mul,hr,hg,one_mul,map_use,mul_assoc]

#print axioms UniformDescent.solutions
#print axioms old_B
end
end Seven.Tower.Uniform
