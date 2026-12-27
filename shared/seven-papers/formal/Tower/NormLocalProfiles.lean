import Tower.NormSelectedPlaces
import Tower.NormRowData

namespace Seven.Tower.Norm
open Primes
noncomputable section

def firstSeed (b : Bool) (i : Fin 6) : SeedPair (Step.firstPrime i) (aRow b i) := by
  refine Fin.cases (firstReal b) (fun j => ?_) i
  refine Fin.cases (firstDyadic b) (fun j => ?_) j
  refine Fin.cases (firstAt3 b) (fun j => ?_) j
  refine Fin.cases (firstAt11 b) (fun j => ?_) j
  refine Fin.cases (firstAt71 b) (fun j => ?_) j
  exact Fin.cases (firstAt79 b) (fun k => k.elim0) j

def secondSeed (q : Bool) : SeedPair (if q then 85121 else 19) (bRam q) := by
  cases q
  · exact secondAt19
  · exact secondAt85121

def SeedPair.Applicable {p : ℕ} {r : Row} (H : SeedPair p r) (L : Local) : Prop :=
  ∃ K : SeedKummer (p := p) L, H.left.Geometry K.k ∧ H.right.Geometry K.l

theorem SeedPair.of_applicable {p : ℕ} {r : Row} (H : SeedPair p r) (L : Local)
    (loc : H.Applicable L) : L.Tested r := by
  obtain ⟨K,hl,hr⟩ := loc
  exact H.tested_kummer L K hl hr

namespace Step
variable {D : Data} {V A B U : Type} [Fintype V]
  [AddCommGroup A] [AddCommGroup B] [AddCommGroup U]
attribute [local instance] Primes.Data.normNumberField

theorem first_from_certificates (S : Step D 0 V A B U) (b : Bool)
    (avoid : ¬ D.good 85121)
    (finite : ∀ (i) (h : i ≠ 0) w,
      finitePlace (firstPrime_isPrime h) w ∈ S.support.finite)
    (outside : ∀ v, (∀ i, ¬ S.over v (firstPrime i)) → (S.places v).Outside)
    (atRow : ∀ i v, S.over v (firstPrime i) → (firstSeed b i).Applicable (S.places v) ∨
      (![4,1,1,1,2,2] i = 1 ∧ (S.places v).Outside)) : S.First b :=
  S.first_of_places b (S.first_unique avoid finite) outside
    (fun i v h => (atRow i v h).imp ((firstSeed b i).of_applicable _) id)

theorem second_from_certificates (S : Step D 1 V A B U)
    (left : ∀ w, finitePlace (show Nat.Prime 19 by decide) w ∈ S.support.finite)
    (right : ∀ w, finitePlace (show Nat.Prime 85121 by norm_num) w ∈ S.support.finite)
    (core : ∀ q v, S.over v (if q then 85121 else 19) → (secondSeed q).Applicable (S.places v))
    (other : ∀ v, ¬ S.over v 19 → ¬ S.over v 85121 → (S.places v).Outside ∨
      (S.over v 2 ∧ secondDyadic.Applicable (S.places v)) ∨
      (S.over v 11 ∧ secondAt11.Applicable (S.places v))) : S.Second := by
  refine S.second_of_places left right ?_
    (fun v hv => (secondSeed false).of_applicable _ (core false v hv))
    (fun v hv => (secondSeed true).of_applicable _ (core true v hv))
  intro v hn hn'
  rcases other v hn hn' with h | ⟨hv,hl⟩ | ⟨hv,hl⟩
  · exact .inl h
  · exact .inr ⟨1,.inl rfl,hv,secondDyadic.of_applicable _ hl⟩
  · exact .inr ⟨2,.inr rfl,hv,secondAt11.of_applicable _ hl⟩

end Step
end
#print axioms SeedPair.of_applicable
#print axioms Step.first_from_certificates
#print axioms Step.second_from_certificates
end Seven.Tower.Norm
