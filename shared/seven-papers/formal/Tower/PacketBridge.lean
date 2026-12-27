import Tower.UniformCounts
import Tower.UniformBatch
import Tower.DescentBridge
import Tower.NormSteps

namespace Seven.Tower.PacketBridge
open Seven.Descent Seven.Descent.Global Seven.Tower.Uniform Seven.Tower.Packets
open Seven.Tower.LocalGlobal Seven.Tower.Primes
noncomputable section

variable {N : IntermediateField ℚ Data.L} [FiniteDimensional ℚ N] [IsGalois ℚ N]
    {B : SignAction.FieldInputs N} (F : PrimeFamily B)

def twist (D : Data) (S : Finset ℕ) (u v : Bool) : ℤ :=
  baseTwist u v * ↑(∏ j ∈ S, D.P j * D.Q j)

theorem twist_Q (D : Data) (S : Finset ℕ) (u v : Bool) :
    (twist D S u v : ℚ) = Norm.baseTwist D S u v := by
  rw [Norm.twist_eq,twist,show baseTwist u v = (Norm.oldJ u v).twist by
    cases u <;> cases v <;> decide +kernel]
  push_cast <;> rfl

theorem twist_abs (D : Data) (S : Finset ℕ) (hs : S.Nonempty) (u v : Bool) :
    (twist D S u v).natAbs = (baseTwist u v).natAbs * ∏ i, family D (selection S hs) i := by
  rw [twist,Int.natAbs_mul,Int.natAbs_natCast,selection_prod]

def first : Finset ℕ := {0}
lemma first_ne : first.Nonempty := ⟨0,by simp [first]⟩
lemma first_eq : first.card-1 = 0 := by decide

theorem first_twist (u v : Bool) :
    twist F.D first u v = (firstRun .J u v).twist ∧
    twist F.D first u v = (firstRun .B u v).twist := by
  simp only [twist,first,Finset.prod_singleton]
  rw [show F.D.P 0 = 797 from F.D.zero,show F.D.Q 0 = 1181 from F.D.one]
  cases u <;> cases v <;> decide +kernel

variable {A C : Type} [AddCommGroup A] [AddCommGroup C] {r : ℕ}
    (J : RationalExact A r) (M : RationalExact C r)
    {S : Finset ℕ} (hs : S.Nonempty) (u v : Bool)
    {AJ : JGeometry (u:=u) (v:=v) (locJ:=J.loc) (δJ:=J.δ) F.D (selection S hs) (twist F.D S u v)}
    {AB : BGeometry (u:=u) (v:=v) (locB:=M.loc) (δB:=M.δ) F.D (selection S hs) (twist F.D S u v)}
    {V : (l : ℕ) → Subgroup (Fibre .J l)} {η : Old .J (oldPlaces u v) → Bool}
    {z : Bool → Class .B} {p q : Old .B (oldPlaces u v) → Bool}
    {X Y : Type} [AddCommGroup X] [AddCommGroup Y] {r₀ : ℕ}
    (J₀ : RationalExact X r₀) (M₀ : RationalExact Y r₀)
    (SJ : DescentMaps J₀.loc J₀.δ (firstRun .J u v))
    (SB : DescentMaps M₀.loc M₀.δ (firstRun .B u v))
    {SJG : JGeometry (u:=u) (v:=v) (locJ:=J₀.loc) (δJ:=J₀.δ) F.D
      (selection first first_ne) (twist F.D first u v)}
    {SBG : BGeometry (u:=u) (v:=v) (locB:=M₀.loc) (δB:=M₀.δ) F.D
      (selection first first_ne) (twist F.D first u v)}

include SJ in
theorem descent
    (f : A →+ C) (g : C →+ A) (gf : ∀ x, g (f x) = (2:ℕ) • x)
    (Jp : JPacket F.D (selection S hs) AJ V η)
    (Bp : BPacket F.D (selection S hs) AB (archivedBImage u v SB) z p q)
    (Jseed : JPacket F.D (selection first first_ne) SJG V η)
    (Bseed : BPacket F.D (selection first first_ne) SBG (archivedBImage u v SB) z p q)
    (ℓP ℓQ : Class .B →* Sign)
    (markP : ∀ y, p y = readBit (ℓP y.val)) (markQ : ∀ y, q y = readBit (ℓQ y.val))
    (rational : ∀ l, l = 0 ∨ l ∈ oldPlaces u v →
      localize .B l (rat .B 1181) = localize .B l (rat .B 797))
    (marked : ℓP (branchClass (baseTwist u v)) = 1 ∧ ℓQ (branchClass (baseTwist u v)) = 1) :
    Norm.Descent A S u v r := by
  have batch := F.old_batch (selection S hs) (oldPlaces_bound u v)
  have seed := F.old_batch (selection first first_ne) (oldPlaces_bound u v)
  have h := twist_abs F.D S hs u v
  have h₀ := twist_abs F.D first first_ne u v
  refine J.nonempty M hs.ne_empty u v f g gf (JSeedTest V η)
    (BSeedTest (archivedBImage u v SB) z) p q (branchW u v)
    (archive_jBase u v _ SJ ?_) (archive_bBase u v _ _ _ SB ?_)
    (branchW_injective u v) ?_ (Jp.rows batch h) (Bp.rows batch h)
  · exact Jseed.rows seed h₀
  · exact Bseed.rows seed h₀
  · intro i
    rw [markP,markQ]
    exact archived_hands u v SB z ℓP ℓQ rational marked i

end
#print axioms first_twist
#print axioms descent
end Seven.Tower.PacketBridge
