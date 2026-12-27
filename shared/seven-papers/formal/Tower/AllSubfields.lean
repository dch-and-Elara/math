import Tower.Intrinsic

namespace Seven.Tower.Jacobian
open Seven.Tower.Norm Seven.Tower.RationalSites Primes.Data Seven.Characters
noncomputable section

variable (F : Primes.Data) (n : ℕ) (avoid : ¬ F.good 85121)
abbrev Proper := {E : IntermediateField ℚ (F.K n) // E ≠ ⊤}

lemma present (E : Proper F n) :
    ∃ i : (coords F n avoid).Small, ∀ σ : Absolute,
      σ ∈ ((coords F n avoid).smaller i.1.2 i.2.down).H ↔
        ∀ x ∈ E.val, σ x.val = x.val := by
  obtain ⟨e,π,s,h⟩ := F.intermediate n avoid E.val E.property
  exact ⟨⟨⟨e,π⟩,⟨s⟩⟩,h⟩

def projection (E : Proper F n) := Classical.choose (present F n avoid E)
def subgroup (E : Proper F n) :=
  (coords F n avoid).smaller (projection F n avoid E).1.2 (projection F n avoid E).2.down

theorem subgroup_iff (E : Proper F n) (σ : Absolute) :
    σ ∈ (subgroup F n avoid E).H ↔ ∀ x ∈ E.val, σ x.val = x.val :=
  Classical.choose_spec (present F n avoid E) σ

def restrictFrom (E : Proper F n) :
    (subgroup F n avoid E).onField.Classes →+ Sha2 F avoid n :=
  (coords F n avoid).restriction (projection F n avoid E).1.2 (projection F n avoid E).2.down

theorem restriction_agrees (E : Proper F n) (x : (subgroup F n avoid E).onField.cycles) :
    ∃ y : (coords F n avoid).onField.cycles,
      (∀ g : (coords F n avoid).H, ∀ h : (subgroup F n avoid E).H,
        g.val = h.val → y.val g = x.val h) ∧
      restrictFrom F n avoid E ((subgroup F n avoid E).onField.cls x) =
        (coords F n avoid).onField.cls y := by
  let i := projection F n avoid E
  obtain ⟨y,h,hy⟩ := (coords F n avoid).restrict_cocycle i.1.2 i.2.down x
  refine ⟨y,fun g h' he => (h g).trans ?_,hy⟩
  exact congrArg x.val (Subtype.ext he)

def fromSubfields : AddSubgroup (Sha2 F avoid n) :=
  ⨆ E : Proper F n, (restrictFrom F n avoid E).range

lemma fromSubfields_le : fromSubfields F n avoid ≤ (coords F n avoid).properImages := by
  apply iSup_le
  intro E
  exact le_iSup (fun i : (coords F n avoid).Small =>
    ((coords F n avoid).restriction i.1.2 i.2.down).range) (projection F n avoid E)

def Conclusion (F : Primes.Data) (avoid : ¬ F.good 85121) (m : ℕ) : Prop :=
    Module.finrank ℚ (F.K (m+2)) = 2^(m+2) ∧
    Module.rank ℤ ↥(rationalOver (F.K (m+2))) = 0 ∧
    Nat.card (Sha2 F avoid (m+2)) = 2^((8*(m+2)-6)*2^m+8) ∧
    (∀ t : Sha2 F avoid (m+2), (2^(m+4) : ℕ) • t = 0) ∧
    Nonempty ((nsmulAddMonoidHom (α := Sha2 F avoid (m+2)) (2^(m+3))).range ≃+
      (Height.Bit × Height.Bit)) ∧
    ∃ t : Sha2 F avoid (m+2), addOrderOf t = 2^(m+4) ∧
      t ∉ fromSubfields F (m+2) avoid

theorem conclude (m : ℕ)
    (result : Outcome F (J F) geometric (signature F (m+2))) :
    Conclusion F avoid m := by
  obtain ⟨degree,rank,card,kill,p,x,hx,ho⟩ := intrinsic F avoid m result
  exact ⟨degree,rank,card,kill,p,x,hx,fun h => ho (fromSubfields_le F _ avoid h)⟩

end
#print axioms restriction_agrees
#print axioms conclude
end Seven.Tower.Jacobian
