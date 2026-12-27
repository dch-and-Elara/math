import Tower.KummerComplex
import Tower.CasselsKernel

namespace Seven.Tower.Ambient
open Seven.Tower.Norm Seven.Tower.RationalSites
noncomputable section

def singleton (v : Place) : Sites where
  G := Field.absoluteGaloisGroup (completion v)
  group := inferInstance
  top := inferInstance
  V := Empty
  Gv _ := Empty
  res _ := Empty.elim

variable (C : Coeff rational) (v : Place)
def completionModule : Coeff (singleton v) where
  M := C.L v
  ab := inferInstance
  act := C.localAct v
  L _ := PUnit
  abv _ := inferInstance
  embed _ := 0
  localAct _ _ := 0

abbrev LocalPts := ↥(Coeff.fixedPoints (C.localAct v))
abbrev LocalWC := (completionModule C v).Classes

def localDouble : (completionModule C v).resolution.Arrow (completionModule C v).resolution
    (twice (LocalPts C v)) (twice (LocalWC C v)) where
  w := twice (C.L v)
  z := twice (completionModule C v).cycles
  pt _ := rfl
  cl z := map_nsmul (completionModule C v).cls 2 z
  cob _ _ h := (completionModule C v).resolution.B.nsmul_mem h 2

abbrev LocalH := (localDouble C v).Sel

def embedWC : LocalWC C v →+ obstruction C v :=
  QuotientAddGroup.map _ _ (completionModule C v).cycles.subtype
    (by rintro x ⟨a,ha⟩; exact ⟨a,ha⟩)

theorem embedWC_inj : Function.Injective (embedWC C v) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x
  obtain ⟨z,rfl⟩ := QuotientAddGroup.mk'_surjective (completionModule C v).principal x
  intro hz
  apply (QuotientAddGroup.eq_zero_iff _).mpr
  change (QuotientAddGroup.mk' (cob C v).range) z.val = 0 at hz
  change z.val ∈ (cob C v).range
  rw [← QuotientAddGroup.ker_mk' (cob C v).range]
  exact hz

def connectLocal : LocalPts C v →+ LocalH C v :=
  (localDouble C v).proj.comp (localDouble C v).connect

def forgetLocal : LocalH C v →+ obstruction C v :=
  (embedWC C v).comp ((twice (LocalWC C v)).ker.subtype.comp (localDouble C v).ρ)

theorem local_kernel : (connectLocal C v).ker = (twice (LocalPts C v)).range := by
  ext y
  exact (localDouble C v).connect_ker _

theorem local_middle : (connectLocal C v).range = (forgetLocal C v).ker := by
  have he : (connectLocal C v).range = (localDouble C v).δ.range := by
    ext u
    constructor
    · rintro ⟨y,rfl⟩
      exact ⟨QuotientAddGroup.mk' (twice (LocalPts C v)).range y,rfl⟩
    · rintro ⟨y,rfl⟩
      obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective _ y
      exact ⟨x,rfl⟩
  rw [he,(localDouble C v).exactness]
  ext x
  rw [AddMonoidHom.mem_ker,AddMonoidHom.mem_ker]
  change _ ↔ embedWC C v ((localDouble C v).ρ x).val = 0
  rw [← (embedWC C v).map_zero,(embedWC_inj C v).eq_iff]
  exact ⟨fun h => congrArg Subtype.val h,fun h => Subtype.ext h⟩

end
#print axioms local_kernel
#print axioms local_middle
end Seven.Tower.Ambient
