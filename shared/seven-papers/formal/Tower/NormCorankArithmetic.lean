import Tower.NormCorank
import Tower.DoubleHom
import Tower.UniformDiagonalArithmetic

namespace Seven.Tower.Ambient
open Seven.Tower.Norm Seven.Tower.RationalSites

theorem Duality.corank {C D : Coeff rational} (P : Duality C D)
    (R : Diagonal.Reduced C.Classes) (S : Diagonal.Reduced D.Classes) :
    Nat.card R.kerTwo = Nat.card S.kerTwo :=
  R.corank S P.f.push P.g.push (sha_double P.f P.g P.gf) (sha_double P.g P.f P.fg)

theorem Input.corank {d : ℚ} (I : Input d)
    (RJ : Diagonal.Reduced (left d).Classes) (RB : Diagonal.Reduced (right d).Classes) :
    Nat.card RJ.kerTwo = Nat.card RB.kerTwo :=
  I.dual.corank RJ RB

#print axioms Input.corank
end Seven.Tower.Ambient

namespace Seven.Tower.Uniform
open Seven.Descent Seven.Descent.Global Seven.Descent.Archive Seven.Tower.FixedField
open Seven.Tower.LocalGlobal Seven.Tower.Primes Seven.Tower.SignAction Seven.Tower.Packets

variable {S P Q : Type} [AddCommGroup S] [AddCommGroup P] [AddCommGroup Q] {s t k : ℕ}
  (seedJ : RationalExact S s) (base : RationalExact P t) (seedB : RationalExact Q k)
  {B : Built} (F : FullPrimeFamily B) {p q : ℕ} (hp : F.family.D.good p) (hq : F.family.D.good q)

/-- The arithmetic diagonal for the actual two twists, using the maps on
Sha induced by the two isogenies in `Input`. -/
theorem arithmetic_diagonal_of_input (I : Ambient.Input (↑(p*q)))
    (ne : p ≠ q) (sameSide : F.family.D.side p = F.family.D.side q)
    (zeroEdge : F.family.D.edge p q = false)
    (EJ : OldEvaluation .J) (EB : OldEvaluation .B)
    (DJ : UniformDescent (ps := oldPlaces false false) .J (↑(p*q)) (twoPrimes p q)
      (fun _ => Coord) I.j.loc I.j.δ)
    (DB : UniformDescent (ps := oldPlaces false false) .B (↑(p*q)) (twoPrimes p q)
      (fun _ => SplitCoord) I.b.loc I.b.δ)
    (jOld : ∀ l, DJ.oldImage l = EJ.image (↑(p*q)) l)
    (bOld : ∀ l, DB.oldImage l = EB.image (↑(p*q)) l)
    (CJ : JChart DJ (fun i => F.family.inert _ (two_good F hp hq i)))
    (CB : BChart DB (fun i => F.family.split _ (two_good F hp hq i)))
    (jNorm : ∀ i (y : Old .J (oldPlaces false false)), CJ.unit i y.val =
      @rationalUnitSign (twoPrimes p q i) ⟨F.family.D.prime _ (two_good F hp hq i)⟩ (normMap .J y.val))
    (bNorm : ∀ i (y : BaseOld), (CB.coords i).normUnit y.val =
      @rationalUnitSign (twoPrimes p q i) ⟨F.family.D.prime _ (two_good F hp hq i)⟩ (normMap .B y.val))
    (reduceUnit : ∀ i (x : O .B), ¬ F.family.gen (twoPrimes p q i) ∣ x →
      (CB.coords i).unit false (image x) = tok (nonsquare (FirstPair.principal (F.family.gen (twoPrimes p q i))) x))
    (SJ : DescentMaps seedJ.loc seedJ.δ J5)
    (SB₀ : DescentMaps base.loc base.δ B0) (SB : DescentMaps seedB.loc seedB.δ B5)
    (bBase : SB₀.kummer = EB.image 1) (bSeed : SB.kummer = EB.image 941257)
    (jSeed : seedJ.Sel ≃ JRows (JSeedTest (ps := oldPlaces false false) (EJ.image 941257) fixedNorm) 0)
    (RJ : Diagonal.Reduced (Ambient.left (↑(p*q))).Classes)
    (RB : Diagonal.Reduced (Ambient.right (↑(p*q))).Classes) :
    CB.diag DB _ (0,false) = CB.diag DB _ (0,true) :=
  arithmetic_diagonal I.j I.b seedJ base seedB F hp hq ne sameSide zeroEdge EJ EB
    DJ DB jOld bOld CJ CB jNorm bNorm reduceUnit SJ SB₀ SB bBase bSeed jSeed RJ RB (I.corank RJ RB)

#print axioms arithmetic_diagonal_of_input
end Seven.Tower.Uniform
