import ThetaGauge.Witness
import Mathlib.Algebra.MvPolynomial.Eval

open scoped BigOperators Matrix
open Set MvPolynomial

namespace ThetaGauge

universe u

variable {I J : Type*}

def SignsAgree (tests : Finset (MvPolynomial I ℝ)) (x y : I → ℝ) : Prop :=
  ∀ p ∈ tests, (eval x p = 0 ↔ eval y p = 0) ∧ (0 < eval x p ↔ 0 < eval y p)

/-- A semialgebraic set presented by finitely many polynomial sign tests. -/
def IsSemialgebraic (S : Set (I → ℝ)) : Prop :=
  ∃ tests : Finset (MvPolynomial I ℝ),
    ∀ x y, SignsAgree tests x y → (x ∈ S ↔ y ∈ S)

namespace IsSemialgebraic

theorem zero (p : MvPolynomial I ℝ) : IsSemialgebraic {x | eval x p = 0} :=
  ⟨{p}, fun _ _ h => (h p (Finset.mem_singleton_self p)).1⟩

theorem pos (p : MvPolynomial I ℝ) : IsSemialgebraic {x | 0 < eval x p} :=
  ⟨{p}, fun _ _ h => (h p (Finset.mem_singleton_self p)).2⟩

theorem nonneg (p : MvPolynomial I ℝ) : IsSemialgebraic {x | 0 ≤ eval x p} := by
  refine ⟨{p}, fun x y h => ?_⟩
  obtain ⟨hz,hp⟩ := h p (Finset.mem_singleton_self p)
  change (0 ≤ eval x p) ↔ (0 ≤ eval y p)
  simpa only [le_iff_lt_or_eq, eq_comm (a := (0 : ℝ))] using hp.or hz

theorem compl {S : Set (I → ℝ)} (hS : IsSemialgebraic S) : IsSemialgebraic Sᶜ := by
  obtain ⟨p,hp⟩ := hS
  exact ⟨p,fun x y h => not_congr (hp x y h)⟩

theorem inter {S T : Set (I → ℝ)} (hS : IsSemialgebraic S) (hT : IsSemialgebraic T) :
    IsSemialgebraic (S ∩ T) := by
  classical
  obtain ⟨p,hp⟩ := hS
  obtain ⟨q,hq⟩ := hT
  exact ⟨p ∪ q, fun x y h =>
    (hp x y (fun r hr => h r (Finset.mem_union_left _ hr))).and
    (hq x y (fun r hr => h r (Finset.mem_union_right _ hr)))⟩

theorem iInter [Finite J] {S : J → Set (I → ℝ)} (hS : ∀ j, IsSemialgebraic (S j)) :
    IsSemialgebraic (⋂ j, S j) := by
  classical
  let _ := Fintype.ofFinite J
  choose p hp using hS
  refine ⟨Finset.univ.biUnion p,fun x y h => ?_⟩
  simp only [mem_iInter]
  exact forall_congr' fun j => hp j x y fun r hr =>
    h r (Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ j,hr⟩)

end IsSemialgebraic

def project (S : Set ((I ⊕ J) → ℝ)) : Set (I → ℝ) :=
  {x | ∃ y : J → ℝ, Sum.elim x y ∈ S}

/-- Tarski–Seidenberg for coordinate projection of real semialgebraic sets.
Coste, An Introduction to Semialgebraic Geometry, Theorem 2.3, iterated over
the finite coordinates that are projected out. -/
def TarskiSeidenberg : Prop :=
  ∀ {I J : Type u} [Fintype I] [Fintype J] (S : Set ((I ⊕ J) → ℝ)),
    IsSemialgebraic S → IsSemialgebraic (project S)

variable {V : Type u} [Fintype V]

private theorem cone_semialgebraic : IsSemialgebraic {x : V → ℝ | 0 ≤ x} := by
  change IsSemialgebraic {x : V → ℝ | ∀ i, 0 ≤ x i}
  rw [show {x : V → ℝ | ∀ i, 0 ≤ x i} = ⋂ i, {x | 0 ≤ x i} by ext x; simp]
  apply IsSemialgebraic.iInter
  intro i
  simpa using IsSemialgebraic.nonneg (X i)

private noncomputable def dotPoly (i j : Option V) : MvPolynomial (V ⊕ Coordinates V) ℝ :=
  ∑ k, X (.inr (i,k)) * X (.inr (j,k))

@[simp] private theorem eval_dotPoly (z : V ⊕ Coordinates V → ℝ) (i j : Option V) :
    eval z (dotPoly i j) = row (fun k => z (.inr k)) i ⬝ᵥ row (fun k => z (.inr k)) j := by
  simp [dotPoly, row, dotProduct]

private noncomputable def scorePoly : MvPolynomial (V ⊕ Coordinates V) ℝ :=
  ∑ i, X (.inl i) * dotPoly none (some i)^2

@[simp] private theorem eval_scorePoly (z : V ⊕ Coordinates V → ℝ) :
    eval z scorePoly = score (fun i => z (.inl i)) (fun k => z (.inr k)) := by
  simp [scorePoly, score]

private def liftedWitness (Q : V → V → Prop) : Set (V ⊕ Coordinates V → ℝ) :=
  {z | (fun k => z (.inr k)) ∈ witnessSpace Q}

private theorem liftedWitness_semialgebraic (Q : V → V → Prop) :
    IsSemialgebraic (liftedWitness Q) := by
  have he : liftedWitness Q =
      (⋂ i : Option V, {z | eval z (dotPoly i i - 1) = 0}) ∩
        ⋂ e : {e : V × V // Q e.1 e.2},
          {z | eval z (dotPoly (some e.val.1) (some e.val.2)) = 0} := by
    ext z
    simp only [liftedWitness, witnessSpace, mem_ofPred_eq, mem_iInter, mem_inter_iff,
      map_sub, map_one, sub_eq_zero, eval_dotPoly]
    exact and_congr_right fun _ => ⟨fun ho e => ho _ _ e.property,
      fun ho i j hij => ho ⟨(i,j),hij⟩⟩
  classical
  rw [he]
  exact (IsSemialgebraic.iInter fun _ => IsSemialgebraic.zero _).inter
    (IsSemialgebraic.iInter fun _ => IsSemialgebraic.zero _)

private theorem attained_semialgebraic (ts : TarskiSeidenberg.{u}) (Q : V → V → Prop) :
    IsSemialgebraic {x | ∃ u ∈ witnessSpace Q, score x u = 1} := by
  have h := ts _ ((liftedWitness_semialgebraic Q).inter (IsSemialgebraic.zero (scorePoly - 1)))
  convert h using 1
  ext x
  simp [project, liftedWitness, sub_eq_zero]

private theorem exceeds_semialgebraic (ts : TarskiSeidenberg.{u}) (Q : V → V → Prop) :
    IsSemialgebraic {x | ∃ u ∈ witnessSpace Q, 1 < score x u} := by
  have h := ts _ ((liftedWitness_semialgebraic Q).inter (IsSemialgebraic.pos (scorePoly - 1)))
  convert h using 1
  ext x
  simp [project, liftedWitness, sub_pos]

theorem positiveUnit_iff_witnesses (Q : V → V → Prop) (hq : ∀ i j, Q i j → i ≠ j)
    (x : V → ℝ) :
    x ∈ positiveUnit Q ↔ 0 ≤ x ∧ (∃ u ∈ witnessSpace Q, score x u = 1) ∧
      ¬ ∃ u ∈ witnessSpace Q, 1 < score x u := by
  constructor
  · rintro ⟨hx, hw⟩
    have hg := weightedTheta_isGreatest Q hq x
    rw [← W_of_nonneg Q hx, hw, thetaValues_eq_image] at hg
    exact ⟨hx,hg.1,fun ⟨u,hu,hgt⟩ => (not_le_of_gt hgt) (hg.2 ⟨u,hu,rfl⟩)⟩
  · rintro ⟨hx,hat,hgt⟩
    have hg : IsGreatest (Width.thetaValues Q x) 1 := by
      rw [thetaValues_eq_image]
      refine ⟨hat,?_⟩
      rintro _ ⟨u,hu,rfl⟩
      exact le_of_not_gt (fun hs => hgt ⟨u,hu,hs⟩)
    exact ⟨hx,(W_of_nonneg Q hx).trans hg.csSup_eq⟩

theorem positiveUnit_semialgebraic (ts : TarskiSeidenberg.{u}) (Q : V → V → Prop)
    (hq : ∀ i j, Q i j → i ≠ j) : IsSemialgebraic (positiveUnit Q) := by
  have h := cone_semialgebraic.inter
    ((attained_semialgebraic ts Q).inter (exceeds_semialgebraic ts Q).compl)
  convert h using 1
  ext x
  exact positiveUnit_iff_witnesses Q hq x

/-- Interface for the local sign-patch argument in Width.Algebraic. -/
theorem positiveUnit_sign_tests (ts : TarskiSeidenberg.{u}) (Q : V → V → Prop)
    (hq : ∀ i j, Q i j → i ≠ j) :
    ∃ tests : Finset (MvPolynomial V ℝ), ∀ x y,
      (∀ p ∈ tests, (eval y p = 0 ↔ eval x p = 0) ∧ (0 < eval y p ↔ 0 < eval x p)) →
      (y ∈ positiveUnit Q ↔ x ∈ positiveUnit Q) := by
  obtain ⟨tests,h⟩ := positiveUnit_semialgebraic ts Q hq
  exact ⟨tests,fun x y => h y x⟩

end ThetaGauge

#print axioms ThetaGauge.positiveUnit_iff_witnesses
#print axioms ThetaGauge.positiveUnit_sign_tests
