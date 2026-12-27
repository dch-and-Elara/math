import Affine.FullSlice
import Affine.SpectralInvariance

open Finset Matrix
namespace Affine.FiniteAlphabet.Full

variable {I K : Type*} [Fintype I] [DecidableEq I] [LinearOrder I] [Fintype K] [Field K]
set_option linter.unusedSectionVars false

noncomputable def rankMap (A : Matrix I I K) (b : I → K)
    (O P : I → LinearOrder K) (x : I → Rk K) (i : I) : Rk K :=
  (rankList (P i)).symm (affineMap A b (unrank O x) i)

theorem rankMap_surj (A : Matrix I I K) (b : I → K) (hA : IsUnit A.det)
    (O P : I → LinearOrder K) : Function.Surjective (rankMap A b O P) := by
  intro y
  obtain ⟨z,hz⟩ := (affineBijection A b hA).surjective (unrank P y)
  change affineMap A b z = unrank P y at hz
  let x (i : I) := (rankList (O i)).symm (z i)
  have hx : unrank O x = z := by funext i; simp [unrank,x]
  exact ⟨x,funext fun i => by simp [rankMap,hx,hz,unrank]⟩

theorem rankMap_respects (A : Matrix I I K) (b : I → K) (O P : I → LinearOrder K) :
    Respects (supportBits A) (rankMap A b O P) := by
  intro S hS x y hxy i hi
  apply congrArg (rankList (P i)).symm
  simp only [affineMap,Pi.add_apply,mulVec,dotProduct]
  congr 1
  apply sum_congr rfl
  intro j _
  by_cases hj : j ∈ S
  · simp [unrank,hxy j hj]
  · have h : A i j = 0 := by
      by_contra hn
      have hh := (supportBits_one A i j).mpr hn
      rw [hS i hi j hj] at hh
      contradiction
    simp [h]

theorem rankMap_step (A : Matrix I I K) (b : I → K) (O P : I → LinearOrder K)
    (i j : I) (x : I → Rk K) (t : Rk K) :
    rankList (P i) (rankMap A b O P (Function.update x j t) i) =
      rankList (P i) (rankMap A b O P x i) +
        A i j * (rankList (O j) t - rankList (O j) (x j)) := by
  have he : unrank O (Function.update x j t) =
      unrank O x + Pi.single j (rankList (O j) t - rankList (O j) (x j)) := by
    funext k
    by_cases hk : k = j <;> simp [unrank,hk]
  simp only [rankMap,Equiv.apply_symm_apply,he,affineMap,Pi.add_apply,mulVec_add,mulVec_single]
  exact add_right_comm ((A *ᵥ unrank O x) i) (A i j * (rankList (O j) t - rankList (O j) (x j))) (b i)

theorem rank_monotone (O : I → LinearOrder K) (f : (I → K) → ℝ)
    (hf : OrderedCoordinates O f) : Monotone (f ∘ unrank O) := by
  intro x y hxy
  let z (S : Finset I) := patch S x y
  have h (S : Finset I) : f (unrank O x) ≤ f (unrank O (z S)) := by
    induction S using Finset.induction_on with
    | empty => simp [show z ∅ = x by funext i; simp [z,patch]]
    | insert i S hi ih =>
      apply ih.trans
      have h1 : Function.update (z S) i (x i) = z S := by
        funext j
        by_cases hj : j = i <;> simp [z,patch,hj,hi]
      have h2 : Function.update (z S) i (y i) = z (insert i S) := by
        funext j
        by_cases hj : j = i <;> simp [z,patch,hj]
      have h' := hf i (unrank O (z S)) (rankList_mono (O i) (hxy i))
      simpa only [← unrank_update,h1,h2] using h'
  simpa only [Function.comp_apply,show z univ = y by funext i; simp [z,patch]] using h univ

noncomputable def cut (c t : ℝ) : ℝ := if c ≤ t then 1 else 0

theorem cut_mono (c : ℝ) : Monotone (cut c) := by
  intro a b hab
  by_cases h : c ≤ a
  · simp [cut,h,h.trans hab]
  · simp [cut,h]; split <;> norm_num

theorem cut_bool (c t : ℝ) : cut c t = 0 ∨ cut c t = 1 := by unfold cut; split <;> simp

theorem cut_ext {a b : ℝ} (h : ∀ c, cut c a = cut c b) : a = b := by
  rcases lt_trichotomy a b with hab|hab|hab
  · simpa [cut,hab.not_ge] using h b
  · exact hab
  · simpa [cut,hab.not_ge] using h a

theorem cut_pivot (A : Matrix I I K) (b : I → K) (hA : IsUnit A.det)
    (O : I → LinearOrder K) (f g : (I → K) → ℝ) (hfg : f = g ∘ affineMap A b)
    (hf : OrderedCoordinates O f) (he : firstLevel g = firstLevel f)
    (c : ℝ) (i j : I) (hij : Allowed (supportBits A) i j) (x : I → Rk K) :
    cut c (f (unrank O (Function.update x j (rankMap A b O (observedOrder g) x i)))) =
      cut c (f (unrank O x)) := by
  obtain ⟨p,hp,h1,h2⟩ := pivot_ranks A b hA O f g hfg hf he hij x
  let H (t) := cut c (f (unrank O (Function.update x j t)))
  have hh : (fun t => H (p.symm t)) = H := by
    apply monotone_boolean_eq_mean _ _ ((cut_mono c).comp h2) ((cut_mono c).comp h1)
      (fun _ => cut_bool _ _) (fun _ => cut_bool _ _)
    exact Fintype.expect_equiv p.symm _ _ (fun _ => rfl)
  have hpi : p (x j) = rankMap A b O (observedOrder g) x i := by rw [hp]; simp [rankMap]
  rw [← hpi]
  simpa only [H,Equiv.symm_apply_apply,Function.update_eq_self] using
    (congrFun hh (p (x j))).symm

end Affine.FiniteAlphabet.Full

#print axioms Affine.FiniteAlphabet.Full.cut_pivot
