import Tower.NormPlacesCharacters
import Tower.NormPlacesBranches

open NumberField
namespace Seven.Tower.Norm
open Primes Jacobian Seven.Descent Seven.Descent.Global Seven.Descent.Archive
noncomputable section
attribute [local instance] Primes.Data.normNumberField
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

def RationalPlace (D : Data) (n p : ℕ) (v : D.AllPlaces n) : Prop :=
  match v with
  | .inl w => p = 0 ∧ w.IsReal
  | .inr w => p.Prime ∧ overPrime w p ∧
    (Data.primeZ p).ramificationIdxIn (𝓞 (D.K n)) = 1 ∧ D.residue n p = 1

/-- Odd-degree Kummer theory in the rational local quartic algebra.
The two indices refer to doubling, and evaluations are on individual
divisors. The odd good-reduction clause is the unit part of the local
squareclass group in a single unramified factor. -/
structure RationalKummerChart (L : Local) (p : ℕ) (t r : ℤ) where
  K : SeedKummer (p := p) L
  indexL : (twice L.A).range.index = 2^dimension .J p
  indexR : (twice L.B).range.index = 2^dimension .J p
  kerL : K.k.ker = (twice L.A).range
  kerR : K.l.ker = (twice L.B).range
  evalL : ∀ (a : Run) (side : a.side = .J), a.twist = t → Evaluates a (side.symm ▸ K.k)
  evalR : ∀ (a : Run) (side : a.side = .J), a.twist = t*r → Evaluates a (side.symm ▸ K.l)
  branchR : Additive.ofMul (localize .J p (cl (-((t*r : ℤ) : Global.K .J)*Global.theta .J))) ∈ K.l.range
  goodUnit : ∀ {q : ℕ} {fs : List OddFactor} (eq : p = q+1)
    (frame : OddFrame .J (q+1) fs), fs.length = 1 →
    (∀ f ∈ fs, f.degree = 4 ∧ f.multiplicity = 1) →
    ¬ (p : ℤ) ∣ (2*3*11*71 : ℤ)*t → ∀ x,
      K.k x = 0 ∨ K.k x = (eq.symm ▸ (oddDecoder frame).read 2)

/-- Comparison of the rational-place Picard group, the two Kummer
connections and x−T on odd-degree quintics. The parameters are the
integer twist and the integer quadratic radicand. -/
structure RationalKummerRules (D : Data) where
  chart : ∀ n p (v : D.AllPlaces n), RationalPlace D n p v → p = 0 ∨ p ∈ support →
    ∀ t r : ℤ, t ≠ 0 → r ≠ 0 → D.radicand n = r →
    (∃ g, D.stepSign n (placeRestrict D n v g) = true) →
    RationalKummerChart ((actual D n t).completion (D.stepSign n) v) p t r

namespace SeedRow

def Twist {p : ℕ} {a : Side} {d : Decoder (Squareclasses a p)} {ms : List ℕ}
    (R : SeedRow p a d ms) : Option ℤ :=
  match R with
  | .archived a _ _ _ _ _ _ _ _ => some a.twist
  | .unramified _ => none

theorem from_evaluation {p : ℕ} {a : Side} {d : Decoder (Squareclasses a p)} {ms : List ℕ}
    (R : SeedRow p a d ms) {A : Type} [AddCommGroup A] (k : A →+ Squareclasses a p)
    (t : ℤ) (twist : R.Twist = some t)
    (eval : ∀ (r : Run) (side : r.side = a), r.twist = t → Evaluates r (side.symm ▸ k))
    (index : (twice A).range.index = 2^dimension a p) : R.Geometry k := by
  cases R with
  | archived a row m d ha hw hp values count =>
    exact ⟨eval a rfl (Option.some.inj twist),index⟩
  | unramified _ => contradiction

end SeedRow

namespace RationalKummerChart
variable {L : Local} {p : ℕ} {t r : ℤ} (M : RationalKummerChart L p t r)

include M in
theorem archived {row : Row} (P : SeedPair p row)
    (a : P.left.Twist = some t) (b : P.right.Twist = some (t*r)) : P.Applicable L :=
  ⟨M.K,P.left.from_evaluation _ _ a M.evalL M.indexL,
    P.right.from_evaluation _ _ b M.evalR M.indexR⟩

theorem eq_unramified_row {q : ℕ} {fs : List OddFactor} (eq : p = q+1)
    (frame : OddFrame .J (q+1) fs) (h1 : fs.length = 1)
    (h4 : ∀ f ∈ fs, f.degree = 4 ∧ f.multiplicity = 1)
    (unit : ¬ (p : ℤ) ∣ (2*3*11*71 : ℤ)*t) (index : dimension .J p = 1) :
    (∀ x, M.K.k x = 0 ∨ M.K.k x = eq.symm ▸ (oddDecoder frame).read 2) ∧
      M.K.k.ker = (twice L.A).range ∧ (twice L.A).range.index = 2 := by
  exact ⟨M.goodUnit eq frame h1 h4 unit,M.kerL,by rw [M.indexL,index]; decide⟩

end RationalKummerChart

section
open OddArchive
private def f79 : OddFrame .J 79 Jp79.factors := oddFrameOf (by decide +kernel)
private def f19 : OddFrame .J 19 Jp19.factors := oddFrameOf (by decide +kernel)
private def f85121 : OddFrame .J 85121 Jp85121.factors := oddFrameOf (by decide +kernel)

private theorem member_fact {fs : List OddFactor}
    (h : fs.all (fun f => decide (f.degree = 4 ∧ f.multiplicity = 1)) = true) :
    ∀ f ∈ fs, f.degree = 4 ∧ f.multiplicity = 1 :=
  fun f hf => of_decide_eq_true (List.all_eq_true.mp h f hf)

theorem first_seed79 {L : Local} (b : Bool) (M : RationalKummerChart L 79 (firstSeedParam b) (-79)) :
    (firstAt79 b).Applicable L := by
  have left := M.eq_unramified_row (q := 78) rfl f79 rfl (member_fact (by decide +kernel))
    (by cases b <;> decide +kernel) (by decide +kernel)
  cases b
  · exact ⟨M.K,left,(firstAt79 false).right.from_evaluation _ _ rfl M.evalR M.indexR⟩
  · exact ⟨M.K,left,(firstAt79 true).right.from_evaluation _ _ rfl M.evalR M.indexR⟩

theorem second_seed19 {L : Local} (M : RationalKummerChart L 19 1 (-1617299)) :
    secondAt19.Applicable L :=
  ⟨M.K,M.eq_unramified_row (q := 18) rfl f19 rfl (member_fact (by decide +kernel))
    (by decide +kernel) (by decide +kernel),
    secondAt19.right.from_evaluation _ _ rfl M.evalR M.indexR⟩

private def old85121 : Squareclasses .J 85121 := Additive.ofMul (localize .J 85121
  (cl ((1617299 : Global.K .J)*Global.theta .J)))

private theorem old85121_ne : old85121 ≠ 0 := by
  let c := J2_6
  have hc : c ∈ OddArchive.rows := by
    simp only [c,OddArchive.rows,List.mem_cons,eq_self,true_or,or_true]
  have vals : ArchiveValues Archive.J2 [.branch] (oddDecoder f85121) [3] :=
    odd_values_checked c hc rfl f85121
  have eq : old85121 = (oddDecoder f85121).read 3 := by
    have h := List.cons.inj vals.values |>.1
    simp only [atPlace,Witness.eval_representativeCoeffs,Witness.squareclassRepresentative] at h
    exact h
  rw [eq,← (oddDecoder f85121).zero]
  exact fun h => (by decide : (3:ℕ) ≠ 0)
    ((oddDecoder f85121).inj (by decide) (by decide) h)

/-- Over 85121, the common branch class gives equality of the two
ramified Kummer images. The old witness evaluation rule then applies
to the new image, even when the two curves are different local twists. -/
theorem second_seed85121 {L L₀ : Local} {t : ℤ} (unit : ¬ (85121 : ℤ) ∣ t)
    (M : RationalKummerChart L 85121 t (-1617299))
    (M₀ : RationalKummerChart L₀ 85121 1 (-1617299)) : secondAt85121.Applicable L := by
  have hI : dimension .J 85121 = 1 := by decide +kernel
  have left := M.eq_unramified_row (q := 85120) rfl f85121 rfl (member_fact (by decide +kernel))
    (by
      rw [(Nat.prime_iff_prime_int.mp (by norm_num : Nat.Prime 85121)).dvd_mul]
      exact not_or.mpr ⟨by decide,unit⟩) hI
  have old : old85121 ∈ M₀.K.l.range := by exact M₀.branchR
  have fresh : old85121 ∈ M.K.l.range := by
    have a := M.branchR
    have h := branch_at85121_unit ((-1617299 : ℤ) : Global.K .J)
      (Int.cast_ne_zero.mpr (by decide)) t unit
    have e : -((t*(-1617299) : ℤ) : Global.K .J) =
        -(((-1617299 : ℤ) : Global.K .J)*(t : Global.K .J)) := by
      push_cast; ring
    rw [e,h] at a
    exact a
  have ranges : M₀.K.l.range = M.K.l.range := by
    ext a
    rw [line_two _ _ old85121_ne old (range_card_two _ M₀.kerR (by rw [M₀.indexR,hI]; decide)),
      line_two _ _ old85121_ne fresh (range_card_two _ M.kerR (by rw [M.indexR,hI]; decide))]
  refine ⟨M.K,left,?_⟩
  change Evaluates Archive.J2 M.K.l ∧ _
  refine ⟨?_,M.indexR⟩
  have eval := M₀.evalR Archive.J2 rfl rfl
  intro w hp point disjoint nz
  rw [← ranges]
  exact eval w hp point disjoint nz

end
end
#print axioms RationalKummerChart.archived
#print axioms second_seed85121
end Seven.Tower.Norm
