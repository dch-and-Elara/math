import Determinant.FiniteChoice
import Determinant.Space
import Determinant.Stabilizer
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

namespace Journal.Determinant

open Filter Polynomial
open scoped BigOperators

variable {K I : Type*} [Field K] [Fintype I] {n : ℕ}
variable {V : Submodule K (SplitVector K I (n + 1))}

private noncomputable def probePolynomial (f : (I → K) →ₗ[K] K)
    (u v : Frame V) (z : V) : K[X] :=
  ∑ c, C (f (Pi.basisFun K I c)) *
    lineDet
      (Matrix.of (Fin.snoc (fun i => coordinate V c (u i)) (coordinate V c z)))
      (Matrix.of (Fin.snoc (fun i => coordinate V c (v i)) 0))

private theorem eval_probePolynomial (f : (I → K) →ₗ[K] K) (u v : Frame V) (z : V)
    (t : K) : (probePolynomial f u v z).eval t = f (lastMap (u + t • v) z) := by
  classical
  have hdet (c : I) :
      (Matrix.of (Fin.snoc (fun i => coordinate V c (u i)) (coordinate V c z)) +
        t • Matrix.of (Fin.snoc (fun i => coordinate V c (v i)) 0)).det =
        lastMap (u + t • v) z c := by
    change _ = detValue (Fin.snoc _ z.val) c
    rw [detValue_apply]
    congr 1
    ext i j
    refine Fin.lastCases ?_ (fun k => ?_) i
    · simp [Matrix.add_apply, coordinate]
    · simp [Matrix.add_apply, coordinate, smul_eq_mul]
  rw [probePolynomial, show Polynomial.eval t = Polynomial.evalRingHom t from rfl, map_sum]
  simp only [show ∀ p : K[X], Polynomial.evalRingHom t p = p.eval t from fun _ => rfl,
    eval_mul, eval_C, eval_lineDet, hdet]
  have hs := (Pi.basisFun K I).sum_repr (lastMap (u + t • v) z)
  simpa [map_sum, smul_eq_mul, mul_comm] using congrArg f hs

private def multiplyBy (a : I → K) : (I → K) →ₗ[K] (I → K) where
  toFun x := a * x
  map_add' _ _ := mul_add ..
  map_smul' t x := by
    funext i
    change a i * (t * x i) = t * (a i * x i)
    exact mul_left_comm _ _ _

private def HasMaskWitness (a : I → K) (u : Frame V) : Prop :=
  ∃ z : V, a * lastMap u z ∉ detSpace V

private theorem cofinite_maskWitness (a : I → K) :
    CofiniteOnLines (K := K) (HasMaskWitness (V := V) a) := by
  intro u v h
  obtain ⟨t, z, hz⟩ := h
  obtain ⟨f, hf, hvanish⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hz inferInstance
  let g := f.comp (multiplyBy a)
  have hg : (probePolynomial g u v z).eval t ≠ 0 := by
    rw [eval_probePolynomial]
    exact hf
  filter_upwards [eventually_eval_ne_zero hg] with s hs
  rw [eval_probePolynomial] at hs
  refine ⟨z, fun hm => hs ?_⟩
  have hmem : f (a * lastMap (u + s • v) z) ∈ (detSpace V).map f :=
    ⟨_, hm, rfl⟩
  rwa [hvanish, Submodule.mem_bot] at hmem

omit [Fintype I] in
private theorem exists_maskWitness {a : I → K} (ha : a ∉ stabilizer (detSpace V)) :
    ∃ u : Frame V, HasMaskWitness a u := by
  classical
  by_contra h
  apply ha
  rw [mem_stabilizer]
  intro x hx
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨v, rfl⟩
    have hv := not_exists.mp (not_exists.mp h (fun i => v i.castSucc)) (v (Fin.last n))
    have hdet : lastMap (fun i => v i.castSucc) (v (Fin.last n)) =
        detValue (fun i => (v i).val) := by
      change detValue _ = detValue _
      apply congrArg detValue
      funext j
      refine Fin.lastCases ?_ (fun i => ?_) j <;> simp
    rw [hdet] at hv
    exact Classical.not_not.mp hv
  · simp
  · intro x y _ _ hx' hy'
    rw [mul_add]
    exact (detSpace V).add_mem hx' hy'
  · intro t x _ hx'
    change multiplyBy a (t • x) ∈ detSpace V
    rw [map_smul]
    exact (detSpace V).smul_mem t hx'

private def NonconstantMask (I : Type*) := {b : I → Bool // ∃ i j, b i = true ∧ b j = false}

private noncomputable instance : Fintype (NonconstantMask I) := by
  classical
  unfold NonconstantMask
  infer_instance

private def GoodFrame (u : Frame V) : Prop :=
  (∀ c, LinearIndependent K (fun i => coordinate V c (u i))) ∧
    ∀ b : NonconstantMask I, HasMaskWitness (coordinateMask b.val) u

private theorem goodFrame_exists [Infinite K]
    (hsurj : ∀ c, Function.Surjective (coordinate V c))
    (hscalar : ∀ a ∈ stabilizer (detSpace V), ∃ t : K, a = fun _ => t) :
    CofiniteOnLines (K := K) (GoodFrame (V := V)) ∧ ∃ u : Frame V, GoodFrame u := by
  classical
  have hc (c : I) : CofiniteOnLines (K := K)
      (fun u : Frame V => LinearIndependent K (fun i => coordinate V c (u i))) := by
    rintro u v ⟨t, ht⟩
    simp only [Pi.add_apply, Pi.smul_apply, map_add, map_smul] at ht ⊢
    exact eventually_linearIndependent ht
  have ec (c : I) : ∃ u : Frame V, LinearIndependent K (fun i => coordinate V c (u i)) := by
    choose u hu using fun i : Fin n => hsurj c (Pi.basisFun K (Fin (n + 1)) i.castSucc)
    refine ⟨u, ?_⟩
    have hfamily : (fun i => coordinate V c (u i)) =
        (Pi.basisFun K (Fin (n + 1))) ∘ Fin.castSucc := funext hu
    rw [hfamily]
    exact (Pi.basisFun K (Fin (n + 1))).linearIndependent.comp Fin.castSucc
      (Fin.castSucc_injective _)
  have hb (b : NonconstantMask I) : coordinateMask b.val ∉ stabilizer (detSpace V) := by
    intro hm
    obtain ⟨t, ht⟩ := hscalar (coordinateMask b.val) hm
    obtain ⟨i, j, hi, hj⟩ := b.property
    have hi' : (1 : K) = t := by simpa [coordinateMask, hi] using congrFun ht i
    have hj' : (0 : K) = t := by simpa [coordinateMask, hj] using congrFun ht j
    exact one_ne_zero (hi'.trans hj'.symm)
  have jointC := CofiniteOnLines.finite_intersection _ hc ec
  have jointB := CofiniteOnLines.finite_intersection
    (fun b : NonconstantMask I => HasMaskWitness (V := V) (coordinateMask b.val))
    (fun b => cofinite_maskWitness (coordinateMask b.val)) (fun b => exists_maskWitness (hb b))
  exact ⟨jointC.1.and jointB.1, jointC.1.exists_and jointB.1 jointC.2 jointB.2⟩

private theorem scalar_of_stabilizer_range {u : Frame V} (hu : GoodFrame u)
    {a : I → K} (ha : a ∈ stabilizer (LinearMap.range (lastMap u))) :
    ∃ t : K, a = fun _ => t := by
  classical
  by_cases hI : Nonempty I
  · obtain ⟨i⟩ := hI
    refine ⟨a i, ?_⟩
    funext j
    by_contra hj
    obtain ⟨b, hbj, hbi, hb⟩ := exists_separating_mask _ ha hj
    obtain ⟨z, hz⟩ := hu.2 ⟨b, j, i, hbj, hbi⟩
    exact hz (range_lastMap_le_detSpace u (mem_stabilizer.mp hb _ ⟨z, rfl⟩))
  · exact ⟨0, funext fun i => (hI ⟨i⟩).elim⟩

/-- Split determinant-space dimension bound over an infinite field. The rank is (n+1),
so (dim D+ngeq dim V) is the manuscript's inequality with no truncated subtraction. -/
theorem finrank_le_detSpace_add [Infinite K]
    (V : Submodule K (SplitVector K I (n + 1)))
    (hsurj : ∀ c, Function.Surjective (coordinate V c))
    (hscalar : ∀ a ∈ stabilizer (detSpace V), ∃ t : K, a = fun _ => t) :
    Module.finrank K V ≤ Module.finrank K (detSpace V) + n := by
  classical
  obtain ⟨hopen, u₀, hu₀⟩ := goodFrame_exists hsurj hscalar
  let rank (u : {u : Frame V // GoodFrame u}) := Module.finrank K (LinearMap.range (lastMap u.val))
  let : Nonempty {u : Frame V // GoodFrame u} := ⟨⟨u₀, hu₀⟩⟩
  obtain ⟨⟨u, hu⟩, hmax⟩ := exists_maximum_of_bound rank (Module.finrank K (I → K))
    (fun u => (LinearMap.range (lastMap u.val)).finrank_le)
  have hk : LinearMap.ker (lastMap u) ≤ Submodule.span K (Set.range u) := by
    intro z hz
    have hz₀ : lastMap u z = 0 := hz
    obtain ⟨a, ha⟩ := exists_split_combination u z hu.1 hz₀
    have hscalarA (i : Fin n) : ∃ t : K, a i = fun _ => t := by
      apply scalar_of_stabilizer_range hu
      rw [mem_stabilizer]
      rintro _ ⟨w, rfl⟩
      have hrank : ∀ᶠ t : K in cofinite,
          Module.finrank K (LinearMap.range
            (lastMap u + t • lastMap (Function.update u i w))) ≤
          Module.finrank K (LinearMap.range (lastMap u)) := by
        let direction : Frame V := Function.update 0 i w
        filter_upwards [hopen u direction ⟨0, by simpa using hu⟩] with t ht
        have hup : u + t • direction = Function.update u i (u i + t • w) := by
          funext j
          by_cases h : j = i
          · subst j
            simp [direction]
          · simp [direction, Function.update_of_ne h]
        rw [hup] at ht
        rw [← update_lastMap]
        exact hmax ⟨_, ht⟩
      have hmem := direction_maps_ker_to_range (lastMap u)
        (lastMap (Function.update u i w)) hrank hz₀
      rw [replace_lastMap_of_combination u z w i a ha] at hmem
      simpa only [neg_neg] using (LinearMap.range (lastMap u)).neg_mem hmem
    choose s hs using hscalarA
    rw [← Fintype.range_linearCombination, LinearMap.mem_range]
    refine ⟨s, Subtype.ext ?_⟩
    rw [Fintype.linearCombination_apply, ha]
    simp only [Submodule.coe_sum, Submodule.coe_smul]
    apply Finset.sum_congr rfl
    intro i _
    rw [hs]
    rfl
  have hkernel := (Submodule.finrank_mono hk).trans (finrank_range_le_card u)
  simp only [Fintype.card_fin] at hkernel
  have himage := Submodule.finrank_mono (range_lastMap_le_detSpace u)
  have hnull := LinearMap.finrank_range_add_finrank_ker (lastMap u)
  omega

/-- The characteristic-zero statement in the main manuscript, §3. -/
theorem split_determinant_space_dimension [CharZero K]
    (V : Submodule K (SplitVector K I (n + 1)))
    (hsurj : ∀ c, Function.Surjective (coordinate V c))
    (hscalar : ∀ a ∈ stabilizer (detSpace V), ∃ t : K, a = fun _ => t) :
    Module.finrank K V + 1 ≤ Module.finrank K (detSpace V) + (n + 1) := by
  have h := finrank_le_detSpace_add V hsurj hscalar
  omega

#print axioms finrank_le_detSpace_add
#print axioms split_determinant_space_dimension

end Journal.Determinant
