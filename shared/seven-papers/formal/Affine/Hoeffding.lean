import Affine.FiniteSpectrum

open scoped BigOperators
open Finset

namespace Affine.FiniteAlphabet

set_option linter.unusedSectionVars false

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [Fintype R] [CommRing R]

def splice (J : Finset ι) (x y : ι → R) : ι → R := fun i => if i ∈ J then x i else y i

omit [CommRing R] in
theorem posterior_splice [Nonempty R] (J : Finset ι) (f : (ι → R) → ℝ) (x : ι → R) :
    posterior J f x = 𝔼 y, f (splice J x y) := by
  unfold posterior
  rw [Fintype.expect_equiv (nativeSplit J) _ (fun p => f ((nativeSplit J).symm
    ((nativeSplit J x).1, p.2))) (fun y => by
      rfl)]
  rw [← univ_product_univ, expect_product, expect_comm]
  simp

def swapExterior (J : Finset ι) : Equiv.Perm ((ι → R) × (ι → R)) :=
  { toFun := fun x => (splice J x.1 x.2, splice J x.2 x.1)
    invFun := fun x => (splice J x.1 x.2, splice J x.2 x.1)
    left_inv := fun x => by
      ext i <;> by_cases hi : i ∈ J <;> simp [splice, hi]
    right_inv := fun x => by
      ext i <;> by_cases hi : i ∈ J <;> simp [splice, hi] }

theorem mean_prod {α β : Type*} [Fintype α] [Fintype β] (F : α × β → ℝ) :
    (𝔼 z, F z) = 𝔼 x, 𝔼 y, F (x,y) := by
  rw [← univ_product_univ, expect_product]

omit [CommRing R] in
theorem posterior_compose [Nonempty R] (I J : Finset ι) (f : (ι → R) → ℝ) (x : ι → R) :
    posterior I (posterior J f) x = posterior (I ∩ J) f x := by
  simp_rw [posterior_splice]
  rw [← mean_prod (fun p => f (splice J (splice I x p.1) p.2))]
  have h (p : (ι → R) × (ι → R)) :
      splice J (splice I x p.1) p.2 = splice (I ∩ J) x (swapExterior J p).1 := by
    funext i
    by_cases hi : i ∈ I <;> by_cases hj : i ∈ J <;> simp [splice, swapExterior, hi, hj]
  simp_rw [h]
  rw [Fintype.expect_equiv (swapExterior J) _ (fun p => f (splice (I ∩ J) x p.1)) (fun _ => rfl)]
  rw [mean_prod]
  simp

omit [CommRing R] in
theorem posterior_selfAdjoint [Nonempty R] (J : Finset ι) (f g : (ι → R) → ℝ) :
    (𝔼 x, f x * posterior J g x) = 𝔼 x, posterior J f x * g x := by
  simp_rw [posterior_splice, mul_expect, expect_mul]
  rw [← mean_prod (fun p => f p.1 * g (splice J p.1 p.2)),
    ← mean_prod (fun p => f (splice J p.1 p.2) * g p.1)]
  apply Fintype.expect_equiv (swapExterior J)
  intro p
  have h : splice J (splice J p.1 p.2) (splice J p.2 p.1) = p.1 := by
    funext i
    by_cases hi : i ∈ J <;> simp [splice, hi]
  change f p.1 * g (splice J p.1 p.2) =
    f (splice J (splice J p.1 p.2) (splice J p.2 p.1)) * g (splice J p.1 p.2)
  rw [h]

noncomputable def posteriorLin (J : Finset ι) : ((ι → R) → ℝ) →ₗ[ℝ] ((ι → R) → ℝ) where
  toFun := posterior J
  map_add' f g := by
    funext x
    simp [posterior_splice, Pi.add_apply, expect_add_distrib]
  map_smul' a f := by
    funext x
    simp [posterior_splice, Pi.smul_apply, smul_eq_mul, mul_expect]

/-- The support-S component in the orthogonal Hoeffding decomposition. -/
noncomputable def component (S : Finset ι) (f : (ι → R) → ℝ) (x : ι → R) : ℝ :=
  subsetDifference (fun J => posterior J f x) S

theorem sum_components (J : Finset ι) (f : (ι → R) → ℝ) (x : ι → R) :
    ∑ S ∈ Iic J, component S f x = posterior J f x :=
  sum_subsetDifference J _

theorem posterior_component (J S : Finset ι) (f : (ι → R) → ℝ) (x : ι → R) :
    posterior J (component S f) x = if S ⊆ J then component S f x else 0 := by
  classical
  let w (U : Finset ι) := if U ⊆ J then component U f x else 0
  have hsum (T : Finset ι) : posterior (J ∩ T) f x = ∑ U ∈ Iic T, w U := by
    rw [← sum_components (J ∩ T)]
    simp only [w, ← sum_filter]
    congr 1
    ext U
    simp only [mem_Iic, mem_filter]
    rw [subset_inter_iff, and_comm]
  have h := congrFun (unique_subsetDifference (fun T => posterior (J ∩ T) f x) w hsum) S
  change posteriorLin J (component S f) x = w S
  rw [h]
  have defn : component S f = ∑ T ∈ Iic S, IncidenceAlgebra.mu ℝ T S • posterior T f := by
    funext y
    simp [component, subsetDifference, Finset.sum_apply]
  rw [defn, map_sum]
  simp [Finset.sum_apply, subsetDifference, posteriorLin, posterior_compose]

theorem supportMass_component_norm (S : Finset ι) (f : (ι → R) → ℝ) :
    supportMass f S = 𝔼 x, component S f x ^ 2 := by
  have he (g : (ι → R) → ℝ) :
      (𝔼 x, component S f x * g x) =
        ∑ T ∈ Iic S, IncidenceAlgebra.mu ℝ T S * (𝔼 x, posterior T f x * g x) := by
    simp only [component, subsetDifference, sum_mul, expect_sum_comm]
    apply sum_congr rfl
    intro T _
    rw [mul_expect]
    apply expect_congr rfl
    intro x _
    ring
  have henergy (T : Finset ι) : (𝔼 x, posterior T f x * f x) = energy T f := by
    have hf := posterior_selfAdjoint T f (posterior T f)
    simpa only [posterior_compose, inter_self, energy, revealEval, pow_two, mul_comm] using hf
  have hm : (𝔼 x, component S f x * f x) = supportMass f S := by
    rw [he]
    simp only [henergy, supportMass, subsetDifference]
  rw [← hm]
  have ho (T : Finset ι) (hT : T ∈ Iic S) (hn : T ≠ S) :
      (𝔼 x, posterior T f x * component S f x) = 0 := by
    rw [← posterior_selfAdjoint]
    have hST : ¬ S ⊆ T := fun hh => hn (Subset.antisymm (mem_Iic.mp hT) hh)
    simp [posterior_component, hST]
  have hs : (𝔼 x, posterior S f x * component S f x) = 𝔼 x, f x * component S f x := by
    rw [← posterior_selfAdjoint]
    simp [posterior_component]
  symm
  simp only [pow_two]
  rw [he]
  rw [sum_eq_single S]
  · rw [IncidenceAlgebra.mu_self, one_mul, hs]
    simp only [mul_comm]
  · intro T hT hn
    simp [ho T hT hn]
  · simp

theorem hoeffding_orthogonal (S T : Finset ι) (f : (ι → R) → ℝ) (h : S ≠ T) :
    (𝔼 x, component S f x * component T f x) = 0 := by
  have oneSide (U V : Finset ι) (hUV : ¬ U ⊆ V) :
      (𝔼 x, component U f x * component V f x) = 0 := by
    have hid (x : ι → R) : component V f x = posterior V (component V f) x := by
      simp [posterior_component]
    conv_lhs => enter [2, x, 2]; rw [hid]
    rw [posterior_selfAdjoint]
    simp [posterior_component, hUV]
  by_cases hST : S ⊆ T
  · have hTS : ¬ T ⊆ S := fun hh => h (Subset.antisymm hST hh)
    simpa only [mul_comm] using oneSide T S hTS
  · exact oneSide S T hST

omit [CommRing R] in
theorem energy_resampling_pair [Nonempty R] (J : Finset ι) (f : (ι → R) → ℝ) :
    energy J f = 𝔼 x, 𝔼 y, f x * f (splice J x y) := by
  simp_rw [← mul_expect, ← posterior_splice]
  have h := posterior_selfAdjoint J f (posterior J f)
  simpa only [posterior_compose, inter_self, energy, revealEval, pow_two] using h.symm

/-- Product-coordinate resampling, with independent Bernoulli retain decisions. -/
theorem noise_resampling_pairs (ρ : ℝ) (f : (ι → R) → ℝ) :
    resamplingNoise ρ f = ∑ J, maskProb ρ J * (𝔼 x, 𝔼 y, f x * f (splice J x y)) := by
  simp only [resamplingNoise, energy_resampling_pair]

#print axioms supportMass_component_norm
#print axioms noise_resampling_pairs

end Affine.FiniteAlphabet

