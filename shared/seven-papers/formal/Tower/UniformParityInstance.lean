import Tower.UniformCorrection
import Tower.UniformDiagonal
import Tower.RationalExact

namespace Seven.Tower.Uniform
open Seven.Descent Seven.Descent.Global Seven.Descent.Archive
open Seven.Tower.LocalGlobal Seven.Tower.Packets
noncomputable section

section Fibres
variable {H G : Type} [AddCommGroup H] [AddCommGroup G]
  {L : PlaceQ → Type*} [∀ l, AddCommGroup (L l)]
  {loc : ∀ l, G →+ L l} {δ : H →+ G}

def sameTypeFibre (A : DescentMaps loc δ B0) (c : Bool)
    (correct : OldLocal A.kummer (oldPlaces false false) (correction.val * seedClass c))
    (u : Bool) :
    {y : BaseOld // OldLocal A.kummer (oldPlaces false false) (y.val * useBit (seedClass c) u)} ≃ Bool :=
  (correctionFibre (valid_oldPlaces false false) A.kummer (seedClass c) correction correct u).trans
    (archived_branch_pair A).symm

theorem sameTypeMark (A : DescentMaps loc δ B0) (c : Bool)
    (correct : OldLocal A.kummer (oldPlaces false false) (correction.val * seedClass c))
    (χ : Class .B →* Sign) (branch : χ (branchClass 1) = 1) (corr : χ correction.val = 1)
    (y : BaseOld) (u : Bool)
    (ok : OldLocal A.kummer (oldPlaces false false) (y.val * useBit (seedClass c) u)) :
    readBit (χ y.val) = false := by
  have h : χ y.val = 1 := by
    cases u
    · exact archived_branch_span A χ branch y (by simpa using ok)
    · let z := correctionFibre (valid_oldPlaces false false) A.kummer
        (seedClass c) correction correct true ⟨y,ok⟩
      have hz := archived_branch_span A χ branch z.val z.property
      change χ (y.val * correction.val) = 1 at hz
      rwa [map_mul,corr,mul_one] at hz
  rw [h,read_one]

end Fibres

section Parity
variable {A C S P Q : Type} [AddCommGroup A] [AddCommGroup C] [AddCommGroup S]
  [AddCommGroup P] [AddCommGroup Q] {r s t k : ℕ}
  (J : RationalExact A r) (M : RationalExact C r)
  (seedJ : RationalExact S s) (base : RationalExact P t) (seedB : RationalExact Q k)

/-- The one-pair archive and the two-prime shape supply both Selmer
orders for the obstruction. Reduced Tate pairings and the Kummer
sequences are attached to the actual twist in this interface. -/
theorem sameTypeParity {X : Type} (testJ : X → Bool → Prop) (c d₀ d₁ : Bool)
    (SJ : DescentMaps seedJ.loc seedJ.δ J5)
    (B : DescentMaps base.loc base.δ B0) (SB : DescentMaps seedB.loc seedB.δ B5)
    (left : J.Sel ≃ JRows testJ 0) (leftSeed : seedJ.Sel ≃ JRows testJ 0)
    (χ : Class .B →* Sign)
    (right : M.Sel ≃ Diagonal.Rows
      (fun (y : BaseOld) u => OldLocal (a := .B) B.kummer (oldPlaces false false) (y.val * useBit (seedClass c) u))
      (fun y => readBit (χ y.val)) d₀ d₁)
    (old : ∀ p, p = 0 ∨ p ∈ oldPlaces false false → B.kummer p = SB.kummer p)
    (branch : χ (branchClass 1) = 1) (corr : χ correction.val = 1)
    (RJ : Diagonal.Reduced A) (RB : Diagonal.Reduced C)
    (corank : Nat.card RJ.kerTwo = Nat.card RB.kerTwo) :
    d₀ = d₁ := by
  have correct : OldLocal B.kummer (oldPlaces false false) (correction.val * seedClass c) :=
    fun p hp => (old p hp).symm ▸ archived_correction SB c p hp
  let D : Diagonal.Pair d₀ d₁ := {
    A := A
    B := C
    J := RJ
    H := RB
    r := r
    corank := corank
    Y := BaseOld
    old := fun y u => OldLocal B.kummer (oldPlaces false false) (y.val * useBit (seedClass c) u)
    b := fun y => readBit (χ y.val)
    fiber := sameTypeFibre B c correct
    vanish := sameTypeMark B c correct χ branch corr
    jCount := by
      rw [← J.card,Nat.card_congr left,← Nat.card_congr leftSeed,
        selmer_card (first_mem .J false false) SJ]
      rfl
    bCount := (Nat.card_congr right).symm.trans M.card }
  exact D.equal

end Parity

#print axioms sameTypeParity
end
end Seven.Tower.Uniform
