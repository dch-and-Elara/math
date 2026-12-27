import Tower.PacketSlot
import Tower.PacketCurves

namespace Seven.Tower.Curves
open Seven.Descent Seven.Descent.Global Seven.Tower.Primes Seven.Tower.Uniform
open Seven.Tower.Ambient Seven.Tower.RationalSites Seven.Tower.FixedField
open Seven.Tower.PacketBridge
noncomputable section

lemma initial_nd (a : Side) (u v : Bool) : (firstRun a u v).twist ≠ 0 := by
  cases a <;> cases u <;> cases v <;> decide +kernel

variable {B : Built} {F : FullPrimeFamily B} (W : Frames F)
  {EJ : OldEvaluation .J} {EB : OldEvaluation .B}
  {S : Finset ℕ} {hs : S.Nonempty} {u v : Bool}

abbrev Selected (F : FullPrimeFamily B) (EJ : OldEvaluation .J) (EB : OldEvaluation .B)
    (S : Finset ℕ) (hs : S.Nonempty) (u v : Bool) :=
  PacketBatch F EJ EB (family F.family.D (selection S hs)) (twist F.family.D S u v)
    (twistAt F.family S u v) (fun i => (family_ok _ _ i).1)

variable (A : Selected F EJ EB S hs u v) (P : A.LocalPoints W)
  (Jlate : LateKummer .J EJ) (Blate : LateKummer .B EB)
  (z : ∀ p hp x, Located W p hp x → x = false)

def assembleJ : JPacket F.family.D (selection S hs) (A.jGeom u v)
    (EJ.image (baseTwist u v * 941257)) fixedNorm :=
  F.jPacket hs EJ Jlate (A.jGeom u v) A.jOld
    (A.jChart (F.family.old_batch _ (oldPlaces_bound u v))
      (twist_abs F.family.D S hs u v)) (fun _ _ => rfl)

def assembleB : BPacket F.family.D (selection S hs) (A.bGeom u v)
    (EB.image (baseTwist u v * 941257)) seedClass
    (fun y => readBit (seedMark false y.val)) (fun y => readBit (seedMark true y.val)) := by
  let b := F.family.old_batch (selection S hs) (oldPlaces_bound u v)
  let e := twist_abs F.family.D S hs u v
  let tr := A.trace W b e P
  exact F.bPacket hs EB Blate (A.bGeom u v) A.bOld (A.bChart b e tr)
    (fun i y => congrArg (fun f : Class .B →* Sign => f y.val) (A.norm i))
    A.residue (fun i => z _ _ _ (A.located W b e P tr i))

variable (Y : Selected F EJ EB first first_ne u v)

def initialJ := moveDiagram (first_side .J u v)
  (initial_nd _ _ _) (first_twist F.family u v).1 Y.j

def initialB := moveDiagram (first_side .B u v)
  (initial_nd _ _ _) (first_twist F.family u v).2 Y.b

lemma initialB_eq :
    archivedBImage u v (initialB Y).descent = EB.image (baseTwist u v * 941257) := by
  rw [initialB,archivedBImage,move_image,funext Y.bOld]
  simp only [twist,first,Finset.prod_singleton]
  rw [show F.family.D.P 0 = 797 from F.family.D.zero,show F.family.D.Q 0 = 1181 from F.family.D.one]
  rfl

def assembleSelected (p : Y.LocalPoints W) : NonemptyData F.family S hs u v where
  I := A.I
  I₀ := Y.I
  SJ := initialJ Y
  SB := initialB Y
  V := EJ.image (baseTwist u v * 941257)
  η := fixedNorm
  z := seedClass
  ℓP := seedMark false
  ℓQ := seedMark true
  AJ := A.jGeom u v
  AB := A.bGeom u v
  SJG := Y.jGeom u v
  SBG := Y.bGeom u v
  Jp := assembleJ A Jlate
  Bp := by erw [initialB_eq Y]; exact assembleB W A P Blate z
  Jseed := assembleJ Y Jlate
  Bseed := by erw [initialB_eq Y]; exact assembleB W Y p Blate z
  branch := by
    obtain ⟨w,hw⟩ := Y.b.branch
    exact ⟨w,congrArg Additive.toMul hw⟩

end
#print axioms assembleSelected
end Seven.Tower.Curves
