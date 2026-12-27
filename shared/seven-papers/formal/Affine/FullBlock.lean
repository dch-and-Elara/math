import Affine.FullRanks

open Finset Matrix
namespace Affine.FiniteAlphabet.Full

variable {I K : Type*} [Fintype I] [DecidableEq I] [LinearOrder I] [Fintype K] [Field K]
set_option linter.unusedSectionVars false

private theorem oneRow_injective {B : Type*} [DecidableEq B]
    (T : (B → Rk K) → B → Rk K) (i : B)
    (O : LinearOrder K) (π : Rk K ≃ K) (d : K) (hd : d ≠ 0)
    (h : ∀ x a, π (T (Function.update x i a) i) =
      π (T x i) + d * (rankList O a - rankList O (x i))) :
    Function.Injective (fun x => Function.update x i (T x i)) := by
  intro x y he
  have hi : T x i = T y i := by simpa using congrFun he i
  have hy : Function.update x i (y i) = y := by
    funext j
    by_cases hj : j = i
    · simp [hj]
    · simpa only [Function.update_of_ne hj] using congrFun he j
  have h' := h x (y i)
  rw [hy,hi] at h'
  have hz := (mul_eq_zero.mp (add_left_cancel ((add_zero _).trans h')).symm).resolve_left hd
  rw [(rankList O).injective (sub_eq_zero.mp hz),Function.update_eq_self] at hy
  exact hy

theorem source_fixed (A : Matrix I I K) (b : I → K) (hA : IsUnit A.det)
    (hd : ∀ i, A i i ≠ 0) (O P : I → LinearOrder K)
    (hap : ∀ i, TranslationAperiodic K (O i))
    (F : (I → Rk K) → ℝ) (hb : BoolValued F) (hm : Monotone F)
    (hal : ∀ i j, Allowed (supportBits A) i j → ∀ x,
      F (Function.update x j (rankMap A b O P x i)) = F x)
    (S : Finset I) (hS : ClosedRows (supportBits A) S) (a : I) (ha : a ∈ S)
    (hR : ClosedRows (supportBits A) (S \ Affine.component (supportBits A) a))
    (hs : ∀ i j : Affine.component (supportBits A) a, RankInvariant F i.val j.val)
    (x : I → Rk K) :
    F (patch (Affine.component (supportBits A) a) x (rankMap A b O P x)) = F x := by
  let M := supportBits A
  let B := Affine.component M a
  let T := partMap (rankMap A b O P) B x
  let H (z : B → Rk K) := F (fill B x z)
  let D (i j : B) := A i j
  let σ (i : B) := O i
  let π (i : B) := rankList (P i)
  have hD (i : B) : D i i ≠ 0 := hd i
  have hdiag (i : I) : M i i = 1 := (supportBits_one _ _ _).mpr (hd i)
  have ht : Function.Injective T := partMap_injective (rankMap_respects A b O P)
    (rankMap_surj A b hA O P) (component_subset M hS ha) hS hR x
  have hH : Monotone H := by
    intro u v huv
    apply hm
    intro j
    by_cases hj : j ∈ B
    · simpa [fill,hj] using huv ⟨j,hj⟩
    · simp [fill,hj]
  have hsym (i j : B) : RankInvariant H i j := by
    intro v
    unfold H
    rw [fill_swap,hs i j]
  have hstep (i j : B) (v : B → Rk K) (r : Rk K) :
      π i (T (Function.update v j r) i) =
        π i (T v i) + D i j * (rankList (σ j) r - rankList (σ j) (v j)) := by
    simp only [π,T,partMap,fill_update,rankMap_step,fill_in,σ,D]
  have hpiv (i j : B) (hij : D i j ≠ 0) (v : B → Rk K) :
      H (Function.update v j (T v i)) = H v := by
    have hji := ((mem_component M a j).mp j.property).2.trans
      ((mem_component M a i).mp i.property).1
    have hallowed := internal_allowed M hdiag ((supportBits_one A i j).mpr hij) hji
    unfold H
    rw [fill_update]
    exact hal _ _ hallowed _
  have hmix (h3 : ∀ i j : B, ∃ k, k ≠ i ∧ k ≠ j) : ConstantOnMixedExterior H := by
    have hn (i : B) : ∃ j, j ≠ i ∧ D i j ≠ 0 := by
      obtain ⟨j,hji,_⟩ := h3 i i
      obtain ⟨k,hk,hki,hik⟩ := internal_neighbor M (a := a) i.property j.property
        (fun he => hji (Subtype.ext he.symm))
      exact ⟨⟨k,hk⟩,fun he => hki (congrArg Subtype.val he),(supportBits_one _ _ _).mp hik⟩
    exact mixed_inactive σ (fun i => hap i) π D T H (fun _ => hb _) hH hsym ht hD hn hstep hpiv h3
  let _ : NeZero (Fintype.card K) := ⟨Fintype.card_ne_zero⟩
  let v : B → Rk K := fun i => x i
  have hh := block_fixed H (fun _ => hb _) hH hmix T ht
    (fun i => hpiv i i (hD i)) (fun i => oneRow_injective T i (σ i) (π i) _ (hD i) (hstep i i)) v
  have hv : fill B x v = x := by funext j; by_cases h : j ∈ B <;> simp [fill,h,v]
  have hp : fill B x (T v) = patch B x (rankMap A b O P x) := by
    funext j
    by_cases h : j ∈ B <;> simp [T,partMap,hv,patch,fill,h]
  unfold H at hh
  rw [hp,hv] at hh
  exact hh

theorem fixed_diagonal (A : Matrix I I K) (b : I → K) (hA : IsUnit A.det)
    (hd : ∀ i, A i i ≠ 0) (O : I → LinearOrder K)
    (hap : ∀ i, TranslationAperiodic K (O i))
    (f g : (I → K) → ℝ) (hfg : f = g ∘ affineMap A b)
    (hf : OrderedCoordinates O f) (he : firstLevel g = firstLevel f)
    (x : I → Rk K) :
    f (unrank O (rankMap A b O (observedOrder g) x)) = f (unrank O x) := by
  apply cut_ext
  intro c
  let F := cut c ∘ f ∘ unrank O
  have hm : Monotone F := (cut_mono c).comp (rank_monotone O f hf)
  apply peel (rankMap_respects A b O (observedOrder g)) F _ x
  intro S hS a ha hR z
  apply source_fixed A b hA hd O _ hap F (fun _ => cut_bool _ _) hm
    (cut_pivot A b hA O f g hfg hf he c) S hS a ha hR _ z
  intro i j y
  exact congrArg (cut c) (component_rank_symmetry A b hA O f g hfg hf he hd
    i.property j.property y)

end Affine.FiniteAlphabet.Full

#print axioms Affine.FiniteAlphabet.Full.source_fixed
#print axioms Affine.FiniteAlphabet.Full.fixed_diagonal
