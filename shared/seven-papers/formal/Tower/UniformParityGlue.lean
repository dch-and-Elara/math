import Tower.UniformParityInstance
import Tower.UniformSeedSigns
import Tower.UniformOldImage

namespace Seven.Tower.Uniform
open Seven.Descent Seven.Descent.Global Seven.Descent.Archive
open Seven.Tower.LocalGlobal Seven.Tower.Packets
noncomputable section

lemma core_squarePlaces : oldPlaces false false ⊆ squarePairPlaces := by
  intro p hp
  simp only [oldPlaces,squarePairPlaces,Bool.false_eq_true,ite_false,List.append_nil,
    List.mem_cons,List.not_mem_nil,or_false] at hp ⊢
  tauto

variable {A C S P Q : Type} [AddCommGroup A] [AddCommGroup C] [AddCommGroup S]
  [AddCommGroup P] [AddCommGroup Q] {r s t k : ℕ}
  (J : RationalExact A r) (M : RationalExact C r)
  (seedJ : RationalExact S s) (base : RationalExact P t) (seedB : RationalExact Q k)

/-- The two concrete seed characters kill the old branch and correction.
The base and the archive use the same closed-point evaluation at old places. -/
theorem sameTypeParityFromEvaluation {X : Type} (testJ : X → Bool → Prop) (c d₀ d₁ : Bool)
    (SJ : DescentMaps seedJ.loc seedJ.δ J5)
    (B : DescentMaps base.loc base.δ B0) (SB : DescentMaps seedB.loc seedB.δ B5)
    (E : OldEvaluation .B) (valueBase : B.kummer = E.image 1) (valueSeed : SB.kummer = E.image 941257)
    (left : J.Sel ≃ JRows testJ 0) (leftSeed : seedJ.Sel ≃ JRows testJ 0)
    (right : M.Sel ≃ Diagonal.Rows
      (fun (y : BaseOld) u => OldLocal (a := .B) B.kummer (oldPlaces false false)
        (y.val * useBit (seedClass c) u))
      (fun y => readBit (seedMark c y.val)) d₀ d₁)
    (RJ : Diagonal.Reduced A) (RB : Diagonal.Reduced C)
    (corank : Nat.card RJ.kerTwo = Nat.card RB.kerTwo) : d₀ = d₁ := by
  apply sameTypeParity J M seedJ base seedB testJ c d₀ d₁ SJ B SB left leftSeed
    (seedMark c) right _ (seedMark_branch false false c) (seedMark_correction c) RJ RB corank
  intro p hp
  rw [valueBase,valueSeed]
  exact (E.archived_pair 1 one_ne_zero p (hp.imp_right (fun h => core_squarePlaces h))).symm

#print axioms sameTypeParityFromEvaluation
end
end Seven.Tower.Uniform
