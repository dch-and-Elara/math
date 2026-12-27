import Tower.PacketBatch
import Tower.UniformSeedDiagonal
import Tower.UniformPacketArithmetic

namespace Seven.Tower.Curves
open Seven.Descent Seven.Descent.Global Seven.Tower.Primes Seven.Tower.Uniform
open Seven.Tower.Ambient Seven.Tower.RationalSites Seven.Tower.FixedField
open Seven.Tower.PacketBridge
open Seven.Tower.SignAction (seed)
noncomputable section

variable {C : Norm.Coeff rational} {h : Compatible C} {a : Side} {d : ℤ}
  {p : ℕ} {M : Type} [CommGroup M] {E : Etale h a d}

theorem fresh_iff (z : Fresh E p M) (hp : p ∈ support) (x : Class a) :
    z.restrict x ∈ z.image ↔ localize a p x ∈ E.oldImage p := by
  let v : RecordedPlace := ⟨⟨p,.inr z.prime⟩,.inr hp⟩
  let A := localChart v (E.ev v) (E.size v)
  obtain ⟨w,hw⟩ := E.e.surjective (Additive.ofMul x)
  have hx := z.image_iff w
  rw [hw] at hx
  have e := A.mem_iff (localH (place v.val) h w)
  change (E.ev v (localH _ h w)).toMul ∈ A.image ↔ forgetLocal _ _ _ = 0 at e
  rw [E.natural,hw,local_square] at e
  rw [Etale.oldImage,dite_eq_left (show p = 0 ∨ p ∈ support from .inr hp)]
  exact hx.symm.trans e.symm

def moveDiagram {r : Run} (hs : r.side = a) (nd : r.twist ≠ 0)
    (hd : d = r.twist) (T : Etale h a d) : KummerDiagram (loc h) (forgetTwo C) r :=
  seedDiagram hs nd (hd ▸ T)

theorem move_image {r : Run} (hs : r.side = a) (nd : r.twist ≠ 0)
    (hd : d = r.twist) (T : Etale h a d) :
    archivedImage (moveDiagram hs nd hd T).descent hs = T.oldImage := by
  subst d
  exact Etale.archived r hs nd T

variable {B : Built} {F : FullPrimeFamily B} {EJ : OldEvaluation .J} {EB : OldEvaluation .B}

abbrev Probe (F : FullPrimeFamily B) (EJ : OldEvaluation .J) (EB : OldEvaluation .B)
    {p q : ℕ} (hp : F.family.D.good p) (hq : F.family.D.good q) :=
  PacketBatch F EJ EB (twoPrimes p q) (↑(p*q)) ((↑(p*q):ℤ):ℚ) (two_good F hp hq)

lemma probe_abs (p q : ℕ) :
    (↑(p*q):ℤ).natAbs = (baseTwist false false).natAbs * ∏ j, twoPrimes p q j := by
  rw [pair_prod,Fin.prod_univ_one,Fin.prod_univ_one,Int.natAbs_natCast]
  simp [baseTwist,twoPrimes]

variable (A : Probe F EJ EB F.family.D.p0.1 F.family.D.q0.1)

def probeJ := moveDiagram (first_side .J false false) (by decide +kernel)
  (show (↑(797*1181:ℕ):ℤ) = (firstRun .J false false).twist by decide +kernel) A.j

def probeB := moveDiagram (first_side .B false false) (by decide +kernel)
  (show (↑(797*1181:ℕ):ℤ) = (firstRun .B false false).twist by decide +kernel) A.b

theorem probeB_eq : (probeB A).descent.kummer = EB.image 941257 := by
  change archivedImage (probeB A).descent (first_side .B false false) = _
  unfold probeB
  rw [move_image]
  exact funext A.bOld

theorem probe_diag (tr : ∀ i, ∃ l, traceCoord l ∈ (A.H i).image) (i : Index 1) :
    (A.bChart (sameTypeBatch F F.family.D.p0.1 F.family.D.q0.1 (by decide))
      (probe_abs 797 1181) tr).diag _ _ i = false := by
  apply BChart.diagonal_of_generator
  change (A.H i).restrict (image (F.family.gen (seed i.2))) ∈ (A.H i).image
  rw [fresh_iff _ (by change seed i.2 ∈ support; cases i.2 <;> decide), F.family.seed_gen]
  have eq : (probeB A).descent.kummer = A.b.oldImage := by
    rw [probeB_eq]
    exact (funext A.bOld).symm
  rw [← eq]
  exact archived_seed_generator (probeB A).descent i.2

end
#print axioms probe_diag
end Seven.Tower.Curves
