import Tower.AmbientCohomology
import Tower.FreeTorsion

namespace Seven.Tower.Ambient
open Seven.Descent.Global Seven.Tower.Norm Seven.Tower.LocalGlobal Seven.Tower.RationalSites
noncomputable section

variable (C : Coeff rational)
abbrev Points := ↥(Coeff.fixedPoints C.act)

abbrev twice (A : Type) [AddCommGroup A] := nsmulAddMonoidHom (α:=A) 2

/-- The cone of doubling on the continuous crossed-homomorphism complex.
A representative is a cocycle z together with w such that 2z = dw. -/
def doubling : (raw C).resolution.Arrow (raw C).resolution
    (twice (Points C)) (twice (WC C)) where
  w := twice C.M
  z := twice (raw C).cycles
  pt _ := rfl
  cl z := map_nsmul (raw C).cls 2 z
  cob z w h := (raw C).resolution.B.nsmul_mem h 2

abbrev H := (doubling C).Sel
def connect : Points C →+ H C := (doubling C).proj.comp (doubling C).connect
def forgetTwo : H C →+ WC C :=
  (twice (WC C)).ker.subtype.comp (doubling C).ρ

theorem connect_ker : (connect C).ker = (twice (Points C)).range := by
  ext y
  exact (doubling C).connect_ker _

theorem middle : (connect C).range = (forgetTwo C).ker := by
  have eq : (connect C).range = (doubling C).δ.range := by
    ext u
    constructor
    · rintro ⟨y,rfl⟩
      exact ⟨QuotientAddGroup.mk' (twice (Points C)).range y,rfl⟩
    · rintro ⟨y,rfl⟩
      obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective _ y
      exact ⟨x,rfl⟩
  rw [eq,(doubling C).exactness]
  ext x
  exact ⟨fun h => congrArg Subtype.val (show (doubling C).ρ x = 0 from h),
    fun h => Subtype.ext h⟩

theorem range (x : WC C) : x ∈ (forgetTwo C).range ↔ (2:ℕ) • x = 0 := by
  constructor
  · rintro ⟨z,rfl⟩
    exact ((doubling C).ρ z).property
  · intro h
    obtain ⟨z,hz⟩ := (doubling C).ρ_onto ⟨x,h⟩
    exact ⟨z,congrArg Subtype.val hz⟩

variable {C} (h : Compatible C)

def model {T : Type} [AddCommGroup T] [Finite T] {r : ℕ}
    (e : Points C ≃+ (Fin r → ℤ) × T) (h₂ : Nat.card (Two (Points C)) = 2) :
    RationalExact C.Classes r where
  M := Points C
  H := H C
  T := T
  G := WC C
  L p := obstruction C (place p)
  am := inferInstance
  ah := inferInstance
  at' := inferInstance
  ag := inferInstance
  al _ := inferInstance
  ft := inferInstance
  e := e
  tors := (Nat.card_congr (twoCongr e)).symm.trans h₂
  i := connect C
  δ := forgetTwo C
  loc := loc h
  pt := connect_ker C
  ex := middle C
  range2 := range C
  identify := identify h

def exactSequence (h : Compatible C) [Module.Finite ℤ (Points C)]
    (h₂ : Nat.card (Two (Points C)) = 2) :
    RationalExact C.Classes (Module.finrank ℤ (Points C)) :=
  let e := decomposed (Points C)
  let T := Classical.choose e
  let _ := Classical.choose (Classical.choose_spec e)
  let hT := Classical.choose_spec (Classical.choose_spec e)
  let _ := Classical.choose hT
  model h (Classical.choice (Classical.choose_spec hT)) h₂

end
#print axioms middle
#print axioms exactSequence
end Seven.Tower.Ambient
