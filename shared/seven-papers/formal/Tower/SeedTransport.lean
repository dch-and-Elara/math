import Tower.ThreeTransfer

namespace Seven.Tower
open Height TopPair Seven.Characters Seven.Tower.Norm
noncomputable section
variable {T : Type} [AddCommGroup T] {m : ℕ}
  {S : Cube (m+2) → Type} [∀ i, AddCommGroup (S i)]
  (D : Components S T)

/-- Cassels–Tate pairs on the actual summands, before choosing bases. -/
structure PairData (D : Components S T) where
  target : T →+ T →+ QZ
  nd : ∀ x, (∀ y, target x y = 0) → x = 0
  pair : ∀ a, S a →+ S a →+ QZ
  alt : ∀ a x, pair a x x = 0
  sep : ∀ a x, (∀ y, pair a x y = 0) → x = 0
  adjoint : ∀ a x t, pair a x (D.cor a t) = target (D.res a x) t

namespace PairData
variable {D} (P : PairData D)

def pull (a : Cube (m+2)) (b : Height.Plane ≃+ S a) : Alternating QZ where
  pair := {
    toFun := fun x => (P.pair a (b x)).comp b.toAddMonoidHom
    map_zero' := by ext y; simp
    map_add' := by intros; ext y; simp }
  alt x := P.alt _ _
  nd x h := by
    apply b.injective
    rw [map_zero]
    apply P.sep
    intro y
    obtain ⟨z,rfl⟩ := b.surjective y
    exact h z

variable (b₁ : Height.Plane ≃+ S (headChar m 1 0))
  (b₂ : Height.Plane ≃+ S (headChar m 0 1))
  (b₃ : Height.Plane ≃+ S (headChar m 1 1))

def assemble : ThreePlanes T where
  N := (b₁.symm.toAddMonoidHom.comp (D.cor _)).prod
    ((b₂.symm.toAddMonoidHom.comp (D.cor _)).prod (b₃.symm.toAddMonoidHom.comp (D.cor _)))
  R := ((D.res _).comp b₁.toAddMonoidHom).coprod
    (((D.res _).comp b₂.toAddMonoidHom).coprod ((D.res _).comp b₃.toAddMonoidHom))
  a := P.pull _ b₁
  b := P.pull _ b₂
  c := P.pull _ b₃
  target := P.target
  nd := P.nd
  dual := by
    intro x t
    simp [pull,AddMonoidHom.coprod_apply,P.adjoint,add_assoc]

theorem doubled (rest : ∀ a, ¬ special a → ∀ x : S a, (2:ℕ) • x = 0) (t : T) :
    (2:ℕ) • ((2^(m+2):ℕ) • t) = (2:ℕ) •
      (P.assemble b₁ b₂ b₃).R ((P.assemble b₁ b₂ b₃).N t) := by
  simpa [assemble,AddMonoidHom.coprod_apply,add_assoc] using D.three rest t

end PairData
end
#print axioms PairData.doubled
end Seven.Tower
