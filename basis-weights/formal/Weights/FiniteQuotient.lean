import Weights.Periods
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Algebra.Field.ZMod
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.GroupTheory.Perm.Cycle.Type

namespace Journal.Weights

open Set
open scoped DirectSum

/-- The integer `n` annihilates only the zero element. Using `n = 1`
    makes the condition automatic in the characteristic-zero reduction. -/
def NoNTorsion (n : ℕ) (G : Type*) [AddMonoid G] : Prop := ∀ x : G, n • x = 0 → x = 0

theorem noOneTorsion (G : Type*) [AddMonoid G] : NoNTorsion 1 G := by
  intro x hx
  simpa using hx

theorem prime_not_dvd_card_of_noNTorsion {G : Type*} [AddCommGroup G] [Finite G]
    {p : ℕ} (hp : p.Prime) (hG : NoNTorsion p G) : ¬ p ∣ Nat.card G := by
  classical
  let := Fintype.ofFinite G
  let : Fact p.Prime := ⟨hp⟩
  intro hdvd
  obtain ⟨g, hg⟩ := exists_prime_addOrderOf_dvd_card (G := G) p
    (by simpa only [Nat.card_eq_fintype_card] using hdvd)
  have hz : g = 0 := hG g (by rw [← hg]; exact addOrderOf_nsmul_eq_zero g)
  exact hp.ne_one (by simpa [hz] using hg.symm)

theorem isAddFG_closure_finite {G : Type*} [AddCommGroup G] {P : Set G} (hP : P.Finite) :
    IsAddFG (AddSubgroup.closure P) :=
  AddSubgroup.isAddFG_iff_finite.mpr ⟨P, hP, rfl⟩

/-- A finite projection of a finitely generated abelian group which separates an
    arbitrary finite set and preserves the specified torsion restriction. -/
theorem exists_finite_projection {G : Type*} [AddCommGroup G] [IsAddFG G]
    {J : Set G} (hJ : J.Finite) {p : ℕ} (hp : 0 < p) (hG : NoNTorsion p G) :
    ∃ (B : Type) (_ : AddCommGroup B) (_ : Finite B) (q : G →+ B),
      InjOn q J ∧ NoNTorsion p B := by
  classical
  obtain ⟨n, ι, hι, a, ha, e, ⟨f⟩⟩ := AddCommGroup.equiv_free_prod_directSum_zmod G
  let A := ⨁ i : ι, ZMod (a i ^ e i)
  let : ∀ i, NeZero (a i ^ e i) := fun i => ⟨pow_ne_zero _ (ha i).ne_zero⟩
  have hA : Finite A := Finite.of_equiv (∀ i : ι, ZMod (a i ^ e i)) DFinsupp.equivFunOnFintype.symm
  have hAtorsion : NoNTorsion p A := by
    intro x hx
    have he : p • ((0 : Fin n →₀ ℤ), x) = 0 := Prod.ext (nsmul_zero p) hx
    have hf : f.symm ((0 : Fin n →₀ ℤ), x) = 0 := hG _ (by rw [← map_nsmul, he, map_zero])
    have hf' := congrArg f hf
    rw [f.apply_symm_apply, map_zero] at hf'
    exact congrArg Prod.snd hf'
  let : Finite J := hJ
  let distances : J × J × Fin n → ℕ :=
    fun z => ((f z.2.1.val).1 z.2.2 - (f z.1.val).1 z.2.2).natAbs
  obtain ⟨m, hm⟩ := (Set.finite_range distances).bddAbove
  obtain ⟨L, hL, hLp⟩ := Nat.exists_infinite_primes (max m p + 1)
  let : Fact L.Prime := ⟨hLp⟩
  let B := (Fin n → ZMod L) × A
  let q : G →+ B := {
    toFun := fun x => (fun i => ((f x).1 i : ZMod L), (f x).2)
    map_zero' := by
      apply Prod.ext
      · funext i
        change ((f 0).1 i : ZMod L) = 0
        simp
      · change (f 0).2 = 0
        simp
    map_add' := fun x y => by
      apply Prod.ext
      · funext i
        change ((f (x + y)).1 i : ZMod L) = ((f x).1 i : ZMod L) + ((f y).1 i : ZMod L)
        simp
      · change (f (x + y)).2 = (f x).2 + (f y).2
        simp }
  refine ⟨B, inferInstance, inferInstance, q, ?_, ?_⟩
  · intro x hx y hy hxy
    apply f.injective
    refine Prod.ext ?_ (congrArg (fun z : B => z.2) hxy)
    ext i
    have he : ((f x).1 i : ZMod L) = ((f y).1 i : ZMod L) :=
      congrArg (fun z : B => z.1 i) hxy
    have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ L).mp he
    have hdist : ((f y).1 i - (f x).1 i).natAbs ≤ m :=
      hm ⟨(⟨x, hx⟩, ⟨y, hy⟩, i), rfl⟩
    have hlt : ((f y).1 i - (f x).1 i).natAbs < (L : ℤ).natAbs := by
      simp only [Int.natAbs_natCast]
      exact hdist.trans_lt (by omega)
    exact (sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd hlt)).symm
  · intro x hx
    refine Prod.ext (funext fun i => ?_) (hAtorsion x.2 (congrArg Prod.snd hx))
    have hpL : p < L := by omega
    have hunit : (p : ZMod L) ≠ 0 := fun he =>
      (Nat.not_dvd_of_pos_of_lt hp hpL) ((ZMod.natCast_eq_zero_iff p L).mp he)
    have hcoord : p • x.1 i = 0 := congrArg (fun z : B => z.1 i) hx
    have hx' : (p : ZMod L) * x.1 i = 0 := by simpa only [nsmul_eq_mul] using hcoord
    exact (mul_eq_zero.mp hx').resolve_left hunit

/-- Choose a finite weight group which preserves all labels and sums, and whose
    projected sum set has no new period. -/
theorem exists_aperiodic_finite_projection {G : Type*} [AddCommGroup G] [IsAddFG G]
    {P T : Set G} (hP : P.Finite) (hT : T.Finite) (hne : T.Nonempty)
    (ha : Aperiodic T) {p : ℕ} (hp : 0 < p) (hG : NoNTorsion p G) :
    ∃ (B : Type) (_ : AddCommGroup B) (_ : Finite B) (q : G →+ B),
      InjOn q P ∧ (q '' T).ncard = T.ncard ∧ Aperiodic (q '' T) ∧ NoNTorsion p B := by
  obtain ⟨B, hB, hBfin, q, hinj, htorsion⟩ :=
    exists_finite_projection (hP.union (finite_periodTestSet hT)) hp hG
  have hinj' := hinj.mono (Set.subset_union_right : periodTestSet T ⊆ P ∪ periodTestSet T)
  exact ⟨B, hB, hBfin, q, hinj.mono Set.subset_union_left,
    (hinj'.mono Set.subset_union_left).ncard_image,
    aperiodic_image_of_injOn_periodTestSet q hT hne ha hinj', htorsion⟩

end Journal.Weights

#print axioms Journal.Weights.prime_not_dvd_card_of_noNTorsion
#print axioms Journal.Weights.isAddFG_closure_finite
#print axioms Journal.Weights.exists_finite_projection
#print axioms Journal.Weights.exists_aperiodic_finite_projection
