import Tower.UniformFreshKummer

namespace Seven.Tower.Uniform
open Seven.Descent Seven.Descent.Global Seven.Tower.Primes Seven.Tower.FixedField
open Seven.Tower.Ambient Seven.Tower.RationalSites Seven.Tower.Curves Seven.Tower.PacketBridge
noncomputable section

variable {B : Built} (F : FullPrimeFamily B) (EJ : OldEvaluation .J) (EB : OldEvaluation .B)

abbrev CompletedProbe {p q : ℕ} (hp : F.family.D.good p) (hq : F.family.D.good q) :=
  CompletionBatch F EJ EB (twoPrimes p q) (↑(p*q)) ((↑(p*q):ℤ):ℚ) (two_good F hp hq)

abbrev CompletedSelected (S : Finset ℕ) (hs : S.Nonempty) (u v : Bool) :=
  CompletionBatch F EJ EB (family F.family.D (selection S hs)) (twist F.family.D S u v)
    (twistAt F.family S u v) (fun i => (family_ok _ _ i).1)

def completionFrames (roots : ∀ p, ∀ hp : F.family.D.good p, MarkedRoots F hp) : Frames F :=
  fun p hp => (roots p hp).frame

/-- The field decomposition, unramified scalar extensions and actual
point evaluation rules are stated before any Selmer rows or diagonal
comparisons. All Batch coordinates are derived by `toPacket`. -/
structure SystemCompletionInput (T : SeedModel F.family.D false false) where
  EJ : OldCharts .J
  EB : OldCharts .B
  base : ∀ l, T.b.oldImage l = EB.E.image 1 l
  norms : FamilyNorms F
  roots : ∀ p, ∀ hp : F.family.D.good p, MarkedRoots F hp
  probe : ∀ p q, ∀ hp : F.family.D.good p, ∀ hq : F.family.D.good q,
    p ≠ q → CompletedProbe F EJ.E EB.E hp hq
  probe_eval : ∀ p q hp hq ne, ((probe p q hp hq ne).toPacket norms).LocalPoints (completionFrames F roots)
  Jred : ∀ d : ℚ, d ≠ 0 → Diagonal.Reduced (left d).Classes
  Bred : ∀ d : ℚ, d ≠ 0 → Diagonal.Reduced (right d).Classes
  batch : ∀ S, ∀ hs : Finset.Nonempty S, ∀ u v, CompletedSelected F EJ.E EB.E S hs u v
  batch_eval : ∀ S hs u v, ((batch S hs u v).toPacket norms).LocalPoints (completionFrames F roots)

namespace SystemCompletionInput
variable {F} {T : SeedModel F.family.D false false} (R : SystemCompletionInput F T)

def toSystem : System F T where
  EJ := R.EJ
  EB := R.EB
  base := R.base
  frames := completionFrames F R.roots
  probe p q hp hq ne := (R.probe p q hp hq ne).toPacket R.norms
  probe_pts := R.probe_eval
  Jred := R.Jred
  Bred := R.Bred
  batch S hs u v := (R.batch S hs u v).toPacket R.norms
  batch_pts := R.batch_eval

def packet (S : Finset ℕ) (hs : S.Nonempty) (u v : Bool) : NonemptyData F.family S hs u v :=
  R.toSystem.packet S hs u v

end SystemCompletionInput

#print axioms SystemCompletionInput.toSystem
#print axioms SystemCompletionInput.packet
end
end Seven.Tower.Uniform
