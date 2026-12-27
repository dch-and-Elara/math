import Characters.Main
import Mumford.Main
import Tower.Effective
import Tower.PairingMarked
import Tower.PointIndex
import Tower.FieldInputs
import Tower.WeilAnchor
import Tower.PairingOutsideApplication

namespace Seven.Tower.Curves
open Primes Primes.Data Compare FixedField SignAction
open Seven.Tower.Isogeny Seven.Tower.Uniform
noncomputable section

/-- Use a single pair of polarized Jacobians, with the labels of the actual
branch ideals, for every rational twist. This input is independent of the
prime family. No nonzero pairing value is part of the record. -/
structure RationalModels (Kum : KummerTheorem) extends RealizationData Kum where
  anchor : Anchored V
  moving : Pairing.CanonicalGoodAP ct.P
  units : GoodUnits charts
  records : ∀ D, RecordedComparison charts D

/-- The local comparison, polarizations and Kummer readout are needed
uniformly. In particular they are not supplied for selected Selmer classes. -/
def FieldLaws (A : CompletionArithmetic) (Q : Norm.QuarticLocal.KummerTheory) : Prop :=
  ∀ {B : Built} (F : FullPrimeFamily B), ∃ S : StepTheory (data F),
    ∀ {Kum : KummerTheorem} (Z : RationalModels Kum) (V : Concrete), Anchored V →
      Nonempty (Upper V (data F) (S.install A Q Z.units (Z.records _)))

variable {Kum : KummerTheorem}

theorem marked_and_tower (Z : RationalModels Kum) {B : Built}
    (F : FullPrimeFamily B) (A : CompletionArithmetic)
    (abs : RationalCompletions) (rel : RelativeCompletions)
    (Q : Norm.QuarticLocal.KummerTheory) (laws : FieldLaws A Q) :
    (∀ s, Z.charts.MarkedPair s) ∧ FieldStatement abs := by
  obtain ⟨S, read⟩ := laws F
  obtain ⟨U⟩ := read Z Z.V Z.anchor
  exact fromLaws F (S.install A Q Z.units (Z.records _)) Z.toRealizationData A abs rel (U.toExtension Kum F.family.avoid)
    (fun s hx hy => Z.ct.outside Z.moving s hx hy)

/-- The geometric maps and their polarizations must be chosen together.
No assertion is made that arbitrary equivariant maps with the right kernel
are adjoint for the canonical principal polarizations. -/
def PolarizedModels (Kum : KummerTheorem) : Prop :=
  Certificate source target (rootData .J) (rootData .B) →
    ∃ G : BranchRichelotData (rootData .J) (rootData .B),
      ∀ (E : BranchWeilPairing (rootData .J)) (F : BranchWeilPairing (rootData .B)),
        ∃ Z : RealizationData Kum, Z.V = G.realization E F ∧
          Nonempty (Pairing.CanonicalGoodAP Z.ct.P) ∧ GoodUnits Z.charts ∧
          ∀ D, RecordedComparison Z.charts D

theorem rational_models (Weil : BranchWeilTheorem) (models : PolarizedModels Kum) :
    Nonempty (RationalModels Kum) := by
  obtain ⟨G,pol⟩ := models concreteCertificate
  obtain ⟨E⟩ := Weil source (rootData .J)
  obtain ⟨F⟩ := Weil target (rootData .B)
  obtain ⟨Z,h,⟨M⟩,units,records⟩ := pol E F
  refine ⟨Z,?_,M,units,records⟩
  rw [h]
  exact ⟨E.chart_anchored,F.chart_anchored⟩

/-- Field-level R01. The Richelot input is applied to the verified equations.
The same infinite prime family works for all heights and all proper subfields. -/
theorem rankZeroTower (ram : RamificationRules) (ray : NarrowRayExistence)
    (hilbert : HilbertSymbols) (ch : Chebotarev) (Kum : KummerTheorem)
    (Weil : BranchWeilTheorem) (models : PolarizedModels Kum)
    (A : CompletionArithmetic) (abs : RationalCompletions)
    (rel : RelativeCompletions)
    (Q : Norm.QuarticLocal.KummerTheory) (laws : FieldLaws A Q) :
    FieldStatement abs := by
  obtain ⟨Z⟩ := rational_models Weil models
  exact (marked_and_tower Z (sequence ram ray hilbert ch) A abs rel Q laws).2

open Jacobian Seven.Characters Seven.Tower.NormReview
attribute [local instance] Primes.Data.normNumberField

/-- Manuscript indexing. The actual fields and the strict prime sequence
are quantified outside the universal bound on height. -/
theorem rankZeroTower_explicit (ram : RamificationRules) (ray : NarrowRayExistence)
    (hilbert : HilbertSymbols) (ch : Chebotarev) (Kum : KummerTheorem)
    (Weil : BranchWeilTheorem) (models : PolarizedModels Kum)
    (A : CompletionArithmetic) (abs : RationalCompletions)
    (rel : RelativeCompletions)
    (Q : Norm.QuarticLocal.KummerTheory) (laws : FieldLaws A Q) :
    ∃ D : Data, StrictMono D.seq ∧ (∀ i, Nat.Prime (D.seq i)) ∧
      D.P 0 = 797 ∧ D.Q 0 = 1181 ∧ ∃ avoid : ¬D.good 85121,
      ∀ n : ℕ, 2 ≤ n →
        let T := FieldSha (D.K n)
        Module.finrank ℚ (D.K n) = 2^n ∧
        Module.rank ℤ ↥(rationalOver (D.K n)) = 0 ∧
        Nat.card T = 2^((8*n-6)*2^(n-2)+8) ∧
        (∀ t : T, (2^(n+2) : ℕ) • t = 0) ∧
        Nonempty ((nsmulAddMonoidHom (α := T) (2^(n+1))).range ≃+ (Height.Bit × Height.Bit)) ∧
        (∃ H : AddSubgroup T, (∀ h : H, (2^(n+1) : ℕ) • h = 0) ∧
          Nonempty (T ≃+ (ZMod (2^(n+2)) × ZMod (2^(n+2))) × H)) ∧
        (∀ x : T, x ∈ fieldOld D n avoid abs → (2^(n+1) : ℕ) • x = 0) ∧
        (∃ t : T, addOrderOf t = 2^(n+2) ∧ t ∉ fieldOld D n avoid abs) := by
  obtain ⟨D,p,q,avoid,levels,_⟩ := rankZeroTower ram ray hilbert ch Kum Weil models A abs rel Q laws
  refine ⟨D,D.increasing,fun i => D.prime _ (D.ok i).1,p,q,avoid,?_⟩
  intro n hn
  obtain ⟨m,rfl⟩ : ∃ m : ℕ, n = m + 2 := ⟨n-2,by omega⟩
  obtain ⟨⟨deg,rank,card,kill,top,newClass⟩,factors,_,old⟩ := levels m
  exact ⟨deg,rank,by rw [Nat.add_sub_cancel]; exact card,kill,top,factors,old,newClass⟩

end
#print axioms rankZeroTower_explicit
#print axioms marked_and_tower
#print axioms rational_models
#print axioms rankZeroTower
end Seven.Tower.Curves
