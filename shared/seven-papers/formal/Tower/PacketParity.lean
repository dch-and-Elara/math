import Tower.PacketSlot

namespace Seven.Tower.Curves
open Seven.Descent Seven.Descent.Global Seven.Tower.Primes Seven.Tower.Uniform
open Seven.Tower.Ambient Seven.Tower.RationalSites Seven.Tower.FixedField
open Seven.Tower.SignAction (seed)
noncomputable section
variable {B : Built} {F : FullPrimeFamily B} (W : Frames F)
  {EJ : OldEvaluation .J} {EB : OldEvaluation .B}

abbrev FirstProbe (F : FullPrimeFamily B) (EJ : OldEvaluation .J) (EB : OldEvaluation .B) :=
  Probe F EJ EB F.family.D.p0.1 F.family.D.q0.1

variable (S : FirstProbe F EJ EB) (s : S.LocalPoints W)

include s in
lemma beacon (c : Bool) : Located W (seed c) (F.family.good_seed c) false := by
  let b := sameTypeBatch F F.family.D.p0.1 F.family.D.q0.1 (by decide)
  let tr := S.trace W b (probe_abs 797 1181) s
  have e := S.located W b (probe_abs 797 1181) s tr (0,c)
  rw [probe_diag S tr] at e
  exact e

variable {p q : ℕ} {hp : F.family.D.good p} {hq : F.family.D.good q}
  (A : Probe F EJ EB hp hq) (a : A.LocalPoints W)
  (T : SeedModel F.family.D false false) (t : ∀ l, T.b.oldImage l = EB.image 1 l)

include t in
lemma base_image : T.old.Bmap.descent.kummer = EB.image 1 := by
  change archivedImage (seedDiagram (seedSideB false false) (by decide +kernel) T.b).descent (seedSideB false false) = _
  rw [Etale.archived]
  exact funext t

include S a t in
theorem close_pair (ne : p ≠ q) (sides : F.family.D.side p = F.family.D.side q)
    (edge : F.family.D.edge p q = false)
    (RJ : Diagonal.Reduced (left ((↑(p*q):ℤ):ℚ)).Classes)
    (RB : Diagonal.Reduced (right ((↑(p*q):ℤ):ℚ)).Classes)
    (corank : Nat.card RJ.kerTwo = Nat.card RB.kerTwo) :
    ∃ x, Located W p hp x ∧ Located W q hq x := by
  let batch := sameTypeBatch F hp hq ne
  let eq := probe_abs p q
  let tr := A.trace W batch eq a
  let J := A.jChart batch eq
  let M := A.bChart batch eq tr
  let bs := sameTypeBatch F F.family.D.p0.1 F.family.D.q0.1 (by decide)
  let Y := S.jChart bs (probe_abs 797 1181)
  let Y' := firstPairJFromChart S.I.j F EJ (S.jGeom false false) S.jOld Y (fun _ _ => rfl)
  have parity := arithmetic_diagonal A.I.j A.I.b S.I.j T.I.b S.I.b F hp hq ne sides edge
    EJ EB (A.jGeom false false) (A.bGeom false false) A.jOld A.bOld J M (fun _ _ => rfl)
    (fun i y => congrArg (fun f : Class .B →* Sign => f y.val) (A.norm i)) A.residue
    (probeJ S).descent T.old.Bmap.descent (probeB S).descent (base_image T t)
    (probeB_eq S) Y' RJ RB corank
  refine ⟨M.diag _ _ (0,false),A.located W batch eq a tr (0,false),?_⟩
  exact (congrArg (Located W q hq) parity).mpr (A.located W batch eq a tr (0,true))

end
#print axioms close_pair
end Seven.Tower.Curves
