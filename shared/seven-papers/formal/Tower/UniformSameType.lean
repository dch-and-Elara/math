import Tower.UniformParityGlue
import Tower.UniformOldPacket
import Tower.UniformRayPlaces
import Tower.UniformPadicSign

namespace Seven.Tower.Uniform
open Seven.Descent Seven.Descent.Global Seven.Tower.FixedField Seven.Tower.Primes
open Seven.Tower.SignAction Seven.Tower.LocalGlobal Seven.Tower.Packets
noncomputable section

local instance : Fact (Nat.Prime 797) := ⟨FirstPair.primeP.out⟩

def fixedNorm {a : Side} {ps : List ℕ} (y : Old a ps) : Bool :=
  readBit (rationalUnitSign 797 (normMap a y.val))

lemma oldPlaces_norm_basis (u v : Bool) : ∀ p ∈ oldPlaces u v, p ∈ fixedPrimes := by
  intro p h
  have m := uniform_old_subset u v h
  simp only [oldSupport,fixedPrimes,List.mem_cons,List.not_mem_nil,or_false] at m ⊢
  tauto

section TwoPrimes
variable {B : Built} (F : FullPrimeFamily B) {p q : ℕ}
    (hp : F.family.D.good p) (hq : F.family.D.good q)

include F hp hq

lemma two_good (i : Index 1) : F.family.D.good (twoPrimes p q i) := by
  rcases i with ⟨_,i⟩
  cases i
  · exact hp
  · exact hq

theorem sameTypeBatch (ne : p ≠ q) : Batch (oldPlaces false false) (twoPrimes p q) :=
  twoBatch (F.family.D.prime _ hp) (F.family.D.prime _ hq) ne
    (F.family.old_fresh (oldPlaces_bound false false) hp (F.family.prime_large hp))
    (F.family.old_fresh (oldPlaces_bound false false) hq (F.family.prime_large hq))

lemma sameTypeAway (l : ℕ) (hl : l.Prime) (ho : l ∉ oldPlaces false false)
    (hn : ∀ i, l ≠ twoPrimes p q i) : ¬l ∣ 2*3*11*71*((p*q:ℕ):ℤ).natAbs := by
  apply support_product 1 _ (v := twoPrimes p q) (oldPlaces_away false false)
  · rw [pair_prod,Fin.prod_univ_one,Fin.prod_univ_one,Int.natAbs_natCast]
    simp [twoPrimes]
  · exact hl
  · exact ho
  · exact hn
  · exact fun i => F.family.D.prime _ (two_good F hp hq i)

lemma sameTypeEvaluation {a : Side} (E : OldEvaluation a) :
    ∀ l, l = 0 ∨ l ∈ oldPlaces false false → E.image (↑(p*q)) l = E.image 1 l := by
  intro l h
  simpa only [one_mul] using E.two_new F hp hq 1 one_ne_zero l (h.imp_right (fun h => core_squarePlaces h))

lemma sameTypeFirstEvaluation {a : Side} (E : OldEvaluation a) :
    ∀ l, l = 0 ∨ l ∈ oldPlaces false false → E.image (↑(p*q)) l = E.image 941257 l := by
  intro l h
  exact (sameTypeEvaluation F hp hq E l h).trans
    ((E.archived_pair 1 one_ne_zero l (h.imp_right (fun h => core_squarePlaces h))).symm)

variable {H G : Type} [AddCommGroup H] [AddCommGroup G]
  {L : PlaceQ → Type*} [∀ l, AddCommGroup (L l)]
  {loc : ∀ l, G →+ L l} {δ : H →+ G}

def sameTypeJ (ne : p ≠ q) (emb : ScalarEmbeddings .J) (E : OldEvaluation .J)
    (A : UniformDescent (ps := oldPlaces false false) .J (↑(p*q)) (twoPrimes p q)
      (fun _ => Coord) loc δ)
    (value : ∀ l, A.oldImage l = E.image (↑(p*q)) l)
    (C : JChart A (fun i => F.family.inert _ (two_good F hp hq i)))
    (norm : ∀ i (y : Old .J (oldPlaces false false)), C.unit i y.val =
      @rationalUnitSign (twoPrimes p q i) ⟨F.family.D.prime _ (two_good F hp hq i)⟩ (normMap .J y.val)) :
    selmer loc δ ≃ JRows (JSeedTest (ps := oldPlaces false false) (E.image 941257) fixedNorm) 0 := by
  apply (jFlat A (valid_oldPlaces false false) (sameTypeBatch F hp hq ne) _ C (0,false)
    (sameTypeAway F hp hq) _ fixedNorm ?_ ?_ ?_).trans (jRows _ 0)
  · intro i y
    let _ : Fact (twoPrimes p q i).Prime := ⟨F.family.D.prime _ (two_good F hp hq i)⟩
    rw [norm]
    exact congrArg readBit (common_norm _ F (valid_oldPlaces false false)
      (oldPlaces_norm_basis false false) (two_good F hp hq i) y)
  · intro l hl
    rw [value]
    exact sameTypeFirstEvaluation F hp hq E l hl
  · intro l hl i
    exact F.old_column .J emb false false (two_good F hp hq i) l hl

def sameTypeB (ne : p ≠ q) (c : Bool) (tp : side p = c) (tq : side q = c)
    (edge : F.family.D.edge p q = false) (emb : ScalarEmbeddings .B) (E : OldEvaluation .B)
    (A : UniformDescent (ps := oldPlaces false false) .B (↑(p*q)) (twoPrimes p q)
      (fun _ => SplitCoord) loc δ)
    (value : ∀ l, A.oldImage l = E.image (↑(p*q)) l)
    (C : BChart A (fun i => F.family.split _ (two_good F hp hq i)))
    (norm : ∀ i (y : BaseOld), (C.coords i).normUnit y.val =
      @rationalUnitSign (twoPrimes p q i) ⟨F.family.D.prime _ (two_good F hp hq i)⟩ (normMap .B y.val))
    (reduceUnit : ∀ i (x : O .B), ¬ F.family.gen (twoPrimes p q i) ∣ x →
      (C.coords i).unit false (image x) = tok (nonsquare (FirstPair.principal (F.family.gen (twoPrimes p q i))) x)) :
    selmer loc δ ≃ Diagonal.Rows (fun (y : BaseOld) b =>
      OldLocal (E.image 1) (oldPlaces false false) (y.val * useBit (seedClass c) b))
      (fun y => readBit (seedMark c y.val)) (C.diag A _ (0,false)) (C.diag A _ (0,true)) := by
  have t (i : Index 1) : side (twoPrimes p q i) = c := by
    rcases i with ⟨_,i⟩
    cases i
    · exact tp
    · exact tq
  refine sameTypeEquiv F.family.D hp hq ne edge A (sameTypeBatch F hp hq ne) _
    (valid_oldPlaces false false) C ?_ (sameTypeAway F hp hq) (E.image 1) (seedClass c)
    fixedNorm (fun y => readBit (seedMark c y.val)) ?_ ?_ ?_ ?_ ?_
  · intro i j h
    exact F.family.edge_units (two_good F hp hq j) (two_good F hp hq i)
      ((sameTypeBatch F hp hq ne).inj.ne h) _ (reduceUnit i)
  · intro i y
    let _ : Fact (twoPrimes p q i).Prime := ⟨F.family.D.prime _ (two_good F hp hq i)⟩
    rw [norm]
    exact congrArg readBit (common_norm _ F (valid_oldPlaces false false)
      (oldPlaces_norm_basis false false) (two_good F hp hq i) y)
  · intro i y
    have h := F.family.marked_old (valid_oldPlaces false false) (two_good F hp hq i)
      (fun _ h => F.family.old_fresh (oldPlaces_bound false false) h (F.family.prime_large h))
      ((C.coords i).unit false) (seedMark (side (twoPrimes p q i))) (B.uniform_roots false false)
      (reduceUnit i) (fun x hx => seedMark_residue _ x hx) y
    rw [t i] at h
    exact congrArg readBit h
  · intro l hl
    rw [value]
    exact sameTypeEvaluation F hp hq E l hl
  · intro l hl i
    exact F.old_column .B emb false false (two_good F hp hq i) l hl
  · intro l hl i
    have h := F.old_ray (valid_oldPlaces false false) (uniform_old_subset false false)
      (two_good F hp hq i) l hl
    rw [t i] at h
    exact h

end TwoPrimes

#print axioms sameTypeJ
#print axioms sameTypeB
end
end Seven.Tower.Uniform
