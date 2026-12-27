import Tower.DoubleHom
import Tower.BranchSeed
import Tower.JacobianTower

namespace Seven.Tower.Curves
open Seven.Descent Seven.Descent.Global Seven.Tower.Primes Seven.Tower.Uniform
open Seven.Tower.PacketBridge Seven.Tower.Ambient
noncomputable section
variable {N : IntermediateField ℚ Data.L} [FiniteDimensional ℚ N] [IsGalois ℚ N]
    {B : SignAction.FieldInputs N} (F : PrimeFamily B)

abbrev twistAt (S : Finset ℕ) (u v : Bool) := Norm.baseTwist F.D S u v

/-- All packet charts use the actual Kummer cone on the two geometric
coefficient groups. They share the same seed coordinates at old places. -/
structure NonemptyData (S : Finset ℕ) (hs : S.Nonempty) (u v : Bool) where
  I : Input (twistAt F S u v)
  I₀ : Input (twistAt F first u v)
  SJ : KummerDiagram I₀.j.loc I₀.j.δ (firstRun .J u v)
  SB : KummerDiagram I₀.b.loc I₀.b.δ (firstRun .B u v)
  V : (l : ℕ) → Subgroup (Fibre .J l)
  η : Uniform.Old .J (oldPlaces u v) → Bool
  z : Bool → Class .B
  ℓP : Class .B →* Sign
  ℓQ : Class .B →* Sign
  AJ : JGeometry (u:=u) (v:=v) (locJ:=I.j.loc) (δJ:=I.j.δ) F.D (selection S hs)
    (twist F.D S u v)
  AB : BGeometry (u:=u) (v:=v) (locB:=I.b.loc) (δB:=I.b.δ) F.D (selection S hs)
    (twist F.D S u v)
  SJG : JGeometry (u:=u) (v:=v) (locJ:=I₀.j.loc) (δJ:=I₀.j.δ) F.D
    (selection first first_ne) (twist F.D first u v)
  SBG : BGeometry (u:=u) (v:=v) (locB:=I₀.b.loc) (δB:=I₀.b.δ) F.D
    (selection first first_ne) (twist F.D first u v)
  Jp : JPacket F.D (selection S hs) AJ V η
  Bp : BPacket F.D (selection S hs) AB (archivedBImage u v SB.descent) z
    (fun y => readBit (ℓP y.val)) (fun y => readBit (ℓQ y.val))
  Jseed : JPacket F.D (selection first first_ne) SJG V η
  Bseed : BPacket F.D (selection first first_ne) SBG (archivedBImage u v SB.descent) z
    (fun y => readBit (ℓP y.val)) (fun y => readBit (ℓQ y.val))
  branch : ∃ w, (SBG.rootKernel (I₀.b.i w)).val.2 =
    cl (-((twist F.D first u v : ℤ) : K .B) * Global.theta .B)

variable {F} {S : Finset ℕ} {hs : S.Nonempty} {u v : Bool}

theorem NonemptyData.descent (R : NonemptyData F S hs u v) :
    Module.Finite ℤ (Jacobian.J F.D 0 (twistAt F S u v)) ∧
    Norm.Descent (Jacobian.Sh F.D 0 (twistAt F S u v)) S u v
      (Module.finrank ℤ (Jacobian.J F.D 0 (twistAt F S u v))) := by
  refine ⟨R.I.fgJ,?_⟩
  exact PacketBridge.descent F R.I.j R.I.b hs u v R.I₀.j R.I₀.b
    R.SJ.descent R.SB.descent R.I.dual.f.push R.I.dual.g.push R.I.composites
    R.Jp R.Bp R.Jseed R.Bseed R.ℓP R.ℓQ (fun _ => rfl) (fun _ => rfl)
    (rational_eq F R.I₀.b R.SBG R.ℓP R.ℓQ R.Bseed)
    (marked_eq F R.I₀.b R.SBG R.ℓP R.ℓQ R.Bseed R.branch)

end
#print axioms NonemptyData.descent
end Seven.Tower.Curves
