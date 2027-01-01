import Wild.Det
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.RingTheory.Localization.Integer
import Mathlib.LinearAlgebra.LinearIndependent.BaseChange

noncomputable section
namespace Wild.Change
open Module Polynomial
open scoped RatFunc
attribute [-instance] RatFunc.instSMulOfFractionRingPolynomial
attribute [local instance] Polynomial.algebra
variable {K L : Type*} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
set_option maxHeartbeats 1000000

abbrev ι (L : Type*) [Field L] := algebraMap L (RatFunc L)

theorem liftPoly (p : K[X]) :
    algebraMap (RatFunc K) (RatFunc L) (algebraMap K[X] (RatFunc K) p) =
      algebraMap L[X] (RatFunc L) (p.map (algebraMap K L)) := by
  rw [← IsScalarTower.algebraMap_apply K[X] (RatFunc K) (RatFunc L)]
  rfl

theorem liftC (x : K) :
    algebraMap (RatFunc K) (RatFunc L) (ι K x) = ι L (algebraMap K L x) := by
  change algebraMap (RatFunc K) (RatFunc L) (algebraMap K[X] (RatFunc K) (C x)) =
    algebraMap L[X] (RatFunc L) (C (algebraMap K L x))
  rw [liftPoly,Polynomial.map_C]

theorem coeffs {I : Type*} [Fintype I] (v : I → L) (p : I → K[X])
    (h : ∑ i, algebraMap K[X] (RatFunc K) (p i) • ι L (v i) = 0) (n : ℕ) :
    ∑ i, (p i).coeff n • v i = 0 := by
  have hp : (∑ i, (p i).map (algebraMap K L) * Polynomial.C (v i)) = 0 := by
    apply IsFractionRing.injective L[X] (RatFunc L)
    rw [map_sum,map_zero]
    change (∑ i, algebraMap (RatFunc K) (RatFunc L) (algebraMap K[X] (RatFunc K) (p i)) * ι L (v i)) = 0 at h
    simp only [liftPoly] at h
    simp only [map_mul]
    exact h
  have := congrArg (lcoeff L n) hp
  simpa only [map_sum,map_zero,lcoeff_apply,coeff_mul_C,coeff_map,Algebra.smul_def] using this

theorem den {I : Type*} [Finite I] (a : I → RatFunc K) :
    ∃ (b : RatFunc K) (p : I → K[X]), b ≠ 0 ∧ ∀ i, algebraMap K[X] (RatFunc K) (p i) = b * a i := by
  obtain ⟨b,hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors K[X]) a
  choose p hp using fun i => (show ∃ x, algebraMap K[X] (RatFunc K) x = b.val • a i from hb i)
  exact ⟨algebraMap K[X] _ b.val,p,
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (nonZeroDivisors.ne_zero b.property),
    fun i => by rw [hp,Algebra.smul_def]⟩



theorem constLI {I : Type*} [Fintype I] {v : I → L}
    (h : LinearIndependent K v) : LinearIndependent (RatFunc K) (fun i => ι L (v i)) := by
  rw [Fintype.linearIndependent_iff]
  intro a ha i
  obtain ⟨b,p,hb,hp⟩ := den a
  have hz : ∑ i, algebraMap K[X] (RatFunc K) (p i) • ι L (v i) = 0 := by
    simp_rw [hp,mul_smul,← Finset.smul_sum,ha,smul_zero]
  have hi : p i = 0 := by
    ext n
    rw [coeff_zero]
    exact Fintype.linearIndependent_iff.mp h _ (coeffs v p hz n) i
  exact (mul_eq_zero.mp ((hp i).symm.trans (by rw [hi,map_zero]))).resolve_left hb

theorem rowLI {I J : Type*} [Fintype I] {v : I → J → L}
    (h : LinearIndependent K v) : LinearIndependent (RatFunc K) (fun i j => ι L (v i j)) := by
  rw [Fintype.linearIndependent_iff]
  intro a ha i
  obtain ⟨b,p,hb,hp⟩ := den a
  have hh (n : ℕ) : ∑ i, (p i).coeff n • v i = 0 := by
    funext j
    rw [Finset.sum_apply]
    have hh := congrFun ha j
    simp only [Finset.sum_apply,Pi.smul_apply,Pi.zero_apply] at hh ⊢
    apply coeffs (fun i => v i j) p
    simp_rw [hp,mul_smul,← Finset.smul_sum,hh,smul_zero]
  have hi : p i = 0 := by
    ext n
    rw [coeff_zero]
    exact Fintype.linearIndependent_iff.mp h _ (hh n) i
  exact (mul_eq_zero.mp ((hp i).symm.trans (by rw [hi,map_zero]))).resolve_left hb

theorem liftScale (a : K) (x : L) : ι L (a • x) = ι K a • ι L x := by
  rw [Algebra.smul_def, map_mul,Algebra.smul_def, liftC]

theorem ratFinite (K L : Type*) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] :
    Module.Finite (RatFunc K) (RatFunc L) :=
  finite_of_finrank_pos (by rw [RatFunc.finrank_ratFunc_ratFunc]; exact finrank_pos)

theorem ratInfinite (K : Type*) [Field K] : Infinite (RatFunc K) :=
  Infinite.of_injective (algebraMap K[X] (RatFunc K)) (IsFractionRing.injective _ _)


def lifted (D : Submodule K L) : Submodule (RatFunc K) (RatFunc L) :=
  Submodule.span (RatFunc K) (Set.range fun d : D => ι L d.val)

theorem coordinates (D : Submodule K L) {x : RatFunc L} (hx : x ∈ lifted D) :
    ∃ a : Fin (finrank K D) → RatFunc K, ∑ i, a i • ι L (finBasis K D i).val = x := by
  rw [← Submodule.mem_span_range_iff_exists_fun]
  revert hx
  suffices h : lifted D ≤ Submodule.span (RatFunc K)
      (Set.range fun i => ι L (finBasis K D i).val) from fun hx => h hx
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨d,rfl⟩
  have h := congrArg (fun y : D => ι L y.val) ((finBasis K D).sum_repr d)
  simp only [Submodule.coe_sum, Submodule.coe_smul, map_sum, liftScale] at h
  dsimp only
  rw [← h]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩)

theorem scalarLift [Finite K] {r : ℕ} (V : Submodule K (Fin r → L)) (D : Submodule K L)
    (hs : ∀ c : L, (∀ z : Fin r → Fin r → L, (∀ i, z i ∈ V) → c * det z ∈ D) →
      ∃ a : K, algebraMap K L a = c)
    {c : RatFunc L} (hc : ∀ z : Fin r → Fin r → L, (∀ i, z i ∈ V) →
      c * ι L (det z) ∈ lifted D) : ∃ a : RatFunc K, algebraMap (RatFunc K) (RatFunc L) a = c := by
  classical
  let : Module.Finite (RatFunc K) (RatFunc L) := ratFinite K L
  let b := finBasis K L
  have hli : LinearIndependent (RatFunc K) (fun i => ι L (b i)) := constLI b.linearIndependent
  have htop := hli.span_eq_top_of_card_eq_finrank' (by
    rw [RatFunc.finrank_ratFunc_ratFunc,Fintype.card_fin])
  obtain ⟨a,ha⟩ := (Submodule.mem_span_range_iff_exists_fun (RatFunc K)).mp
    (show c ∈ Submodule.span (RatFunc K) (Set.range fun i => ι L (b i)) by rw [htop]; trivial)
  let Z := Fin r → V
  let g (z : Z) := det fun i => (z i).val
  choose d hd using fun z : Z => coordinates D (hc (fun i => (z i).val) (fun i => (z i).property))

  let : Finite L := Module.finite_of_finite K
  let I := Fin (finrank K L)
  let J := Fin (finrank K D)
  let l : I ⊕ (Z × J) → RatFunc K := Sum.elim a (fun y => d y.1 y.2)
  obtain ⟨e,p,he,hp⟩ := den l
  let A (n : ℕ) := ∑ i, (p (.inl i)).coeff n • b i
  have key (n : ℕ) (z : Z) : A n * g z ∈ D := by
    let u := fun i => b i * g z
    let B := finBasis K D
    let f : I ⊕ J → L := Sum.elim u (fun i => (B i).val)
    let q : I ⊕ J → K[X] := Sum.elim (fun i => p (.inl i)) (fun i => -p (.inr (z,i)))
    have hz : ∑ i, algebraMap K[X] (RatFunc K) (q i) • ι L (f i) = 0 := by
      rw [Fintype.sum_sum_type]
      simp only [q,f,u,Sum.elim_inl,Sum.elim_inr,map_mul,map_neg,hp,l,mul_smul,neg_smul,
        ← smul_mul_assoc,← Finset.sum_mul,← Finset.smul_sum,Finset.sum_neg_distrib]
      rw [ha,smul_mul_assoc]
      change e • (c * ι L (g z)) + -(e • (∑ i, d z i • ι L (finBasis K D i).val)) = 0
      rw [hd]; exact add_neg_cancel _
    have hh := coeffs f q hz n
    rw [Fintype.sum_sum_type] at hh
    have hl := eq_neg_of_add_eq_zero_left hh
    unfold A
    rw [Finset.sum_mul]
    simp_rw [smul_mul_assoc]
    change ∑ i, (q (.inl i)).coeff n • f (.inl i) ∈ D
    rw [hl]
    exact D.neg_mem (D.sum_mem fun i _ => D.smul_mem _ (B i).property)
  choose t ht using fun n => hs (A n) (fun z hz => key n (fun i => ⟨z i,hz i⟩))
  let r := b.repr (1:L)
  have hn : r ≠ 0 := fun h => one_ne_zero (b.repr.injective (h.trans (map_zero b.repr).symm))
  obtain ⟨j,hj⟩ := Finsupp.ne_iff.mp hn
  change r j ≠ 0 at hj
  let t' := p (.inl j) * C (r j)⁻¹
  have ht' (i : I) (n) : (p (.inl i)).coeff n = t n * r i := by
    have h : ∑ k, ((p (.inl k)).coeff n - t n * r k) • b k = 0 := by
      simp_rw [sub_smul,Finset.sum_sub_distrib,mul_smul,← Finset.smul_sum]
      change A n - t n • (∑ k, b.repr 1 k • b k) = 0
      rw [b.sum_repr,Algebra.smul_def,mul_one,ht,sub_self]
    exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp b.linearIndependent _ h i)
  have eqp (i : I) : p (.inl i) = t' * C (r i) := by
    ext n
    unfold t'
    rw [coeff_mul_C,coeff_mul_C,ht',ht',mul_assoc (t n),mul_inv_cancel₀ hj,mul_one]
  let T := algebraMap K[X] (RatFunc K) t'
  have eqA (i : I) : e * a i = T * ι K (r i) := by
    change e * l (.inl i) = _
    rw [← hp,eqp,map_mul]; rfl
  refine ⟨T / e,?_⟩
  rw [map_div₀, div_eq_iff ((map_ne_zero_iff _ (algebraMap (RatFunc K) (RatFunc L)).injective).mpr he)]
  have hh := congrArg (fun z => e • z) ha
  simp only [Finset.smul_sum, ← mul_smul, eqA] at hh
  change (∑ i, (T * ι K (r i)) • ι L (b i)) = e • c at hh
  simp_rw [mul_smul, ← liftScale,← Finset.smul_sum,← map_sum] at hh
  have hr : ∑ i, r i • b i = 1 := b.sum_repr 1
  rw [hr,map_one,Algebra.smul_def,mul_one,Algebra.smul_def,mul_comm _ c] at hh
  exact hh
end Wild.Change
