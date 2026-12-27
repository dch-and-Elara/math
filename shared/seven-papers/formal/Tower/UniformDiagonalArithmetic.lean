import Tower.UniformSameType
import Tower.UniformScalarCompletion

namespace Seven.Tower.Uniform
open Seven.Descent Seven.Descent.Global Seven.Descent.Archive Seven.Tower.FixedField
open Seven.Tower.LocalGlobal Seven.Tower.Primes Seven.Tower.SignAction Seven.Tower.Packets
noncomputable section

variable {A C S P Q : Type} [AddCommGroup A] [AddCommGroup C] [AddCommGroup S]
  [AddCommGroup P] [AddCommGroup Q] {r s t k : ℕ}
  (J : RationalExact A r) (M : RationalExact C r)
  (seedJ : RationalExact S s) (base : RationalExact P t) (seedB : RationalExact Q k)

variable {B : Built} (F : FullPrimeFamily B) {p q : ℕ}
  (hp : F.family.D.good p) (hq : F.family.D.good q)

def firstPairJFromChart (EJ : OldEvaluation .J)
    (DJ : UniformDescent (ps := oldPlaces false false) .J J5.twist (twoPrimes 797 1181)
      (fun _ => Coord) seedJ.loc seedJ.δ)
    (old : ∀ l, DJ.oldImage l = EJ.image 941257 l)
    (CJ : JChart DJ (fun i => F.family.inert _
      (two_good F F.family.D.p0.1 F.family.D.q0.1 i)))
    (norm : ∀ i (y : Old .J (oldPlaces false false)), CJ.unit i y.val =
      @rationalUnitSign (twoPrimes 797 1181 i)
        ⟨F.family.D.prime _ (two_good F F.family.D.p0.1 F.family.D.q0.1 i)⟩ (normMap .J y.val)) :
    seedJ.Sel ≃ JRows (JSeedTest (ps := oldPlaces false false) (EJ.image 941257) fixedNorm) 0 :=
  sameTypeJ F F.family.D.p0.1 F.family.D.q0.1 (by decide) (scalarEmbeddings .J) EJ DJ old CJ norm

/-- Arithmetic instance of the same-type probe. The two kernel
equivalences are constructed from the coordinates, old evaluations,
and the same prime system used for its cross bit. -/
theorem arithmetic_diagonal (ne : p ≠ q) (sameSide : F.family.D.side p = F.family.D.side q)
    (zeroEdge : F.family.D.edge p q = false)
    (EJ : OldEvaluation .J) (EB : OldEvaluation .B)
    (DJ : UniformDescent (ps := oldPlaces false false) .J (↑(p*q)) (twoPrimes p q)
      (fun _ => Coord) J.loc J.δ)
    (DB : UniformDescent (ps := oldPlaces false false) .B (↑(p*q)) (twoPrimes p q)
      (fun _ => SplitCoord) M.loc M.δ)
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
    (RJ : Diagonal.Reduced A) (RB : Diagonal.Reduced C)
    (corank : Nat.card RJ.kerTwo = Nat.card RB.kerTwo) :
    CB.diag DB _ (0,false) = CB.diag DB _ (0,true) := by
  have sides := sameSide
  rw [F.family.side_eq] at sides
  refine sameTypeParityFromEvaluation J M seedJ base seedB _ (side p) _ _ SJ SB₀ SB EB bBase bSeed
    (sameTypeJ F hp hq ne (scalarEmbeddings .J) EJ DJ jOld CJ jNorm) jSeed ?_ RJ RB corank
  have right := sameTypeB F hp hq ne (side p) rfl sides.symm zeroEdge (scalarEmbeddings .B) EB DB bOld CB bNorm reduceUnit
  rw [bBase]
  exact right

#print axioms arithmetic_diagonal
#print axioms firstPairJFromChart
end
end Seven.Tower.Uniform
