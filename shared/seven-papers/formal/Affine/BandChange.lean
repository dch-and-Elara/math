import Affine.BandFourier

open Finset Matrix
open scoped BigOperators
namespace Affine.Band
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

abbrev Change (ι : Type*) := Cube ι ≃ₗ[Bit] Cube ι

def InBands (p : Cube κ →ₗ[Bit] Cube ι) (k : ℕ) (f : Cube ι → ℝ) :=
  ∀ u, ft f u ≠ 0 → ∃ a, wt (u+p a) ≤ k

def Separated (p : Cube κ →ₗ[Bit] Cube ι) (d : ℕ) :=
  ∀ a, a ≠ 0 → d < wt (p a)

lemma separated_inj {p : Cube κ →ₗ[Bit] Cube ι} {d : ℕ} (h : Separated p d) :
    Function.Injective p := by
  intro a b he
  by_contra hn
  have h' := h (a+b) (mt (add_zero_iff a b).mp hn)
  simp [he] at h'

lemma sum_axes (u : Cube ι) : ∑ i ∈ sites u, axis i = u := by
  funext j
  simp only [Finset.sum_apply]
  rcases bit_cases (u j) with h|h <;> simp [axis, Pi.single_apply, h]

lemma wt_sum {α : Type*} (S : Finset α) (v : α → Cube ι) :
    wt (∑ i ∈ S, v i) ≤ ∑ i ∈ S, wt (v i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S h ih =>
    rw [sum_insert h, sum_insert h]
    exact (wt_add _ _).trans (Nat.add_le_add_left ih _)

lemma sites_add_subset (u v : Cube ι) : sites (u+v) ⊆ sites u ∪ sites v := by
  intro i
  simp only [mem_sites, mem_union, Pi.add_apply]
  contrapose!
  simp_all

lemma uses_of_sites {f : Cube ι → ℝ} {J : Finset ι}
    (h : ∀ u, ft f u ≠ 0 → sites u ⊆ J) : Uses f J := by
  intro x y hxy
  rw [expansion f x, expansion f y]
  apply sum_congr rfl
  intro u _
  by_cases hu : ft f u = 0
  · simp [hu]
  rw [ch_eq_walsh, ch_eq_walsh u y]
  have he : walsh (sites u) x = walsh (sites u) y :=
    prod_congr rfl fun i hi => congrArg sign (hxy i (h u hu hi))
  rw [he]

def freqChange (A : Matrix ι ι Bit) (hA : A.det ≠ 0) : Change ι :=
  LinearEquiv.ofBijective Aᵀ.mulVecLin
    (Finite.injective_iff_bijective.mp (show Function.Injective (Aᵀ.mulVec) from
      mulVec_injective_iff_isUnit.mpr ((isUnit_iff_isUnit_det _).mpr
        (isUnit_iff_ne_zero.mpr (by simpa using hA)))))

lemma change_coeff (A : Matrix ι ι Bit) (hA : A.det ≠ 0) (b : Cube ι)
    (f : Cube ι → ℝ) (u : Cube ι) :
    ft (f ∘ affine A b) (freqChange A hA u) = ft f u * ch u b := by
  have h (x : Cube ι) : ch u (affine A b x) = ch (freqChange A hA u) x * ch u b := by
    rw [affine, ch_add_right]
    change eps (u ⬝ᵥ (A *ᵥ x)) * _ = eps ((Aᵀ *ᵥ u) ⬝ᵥ x) * _
    rw [dotProduct_mulVec, mulVec_transpose]
  unfold ft
  rw [expect_mul]
  apply Fintype.expect_equiv (affineEquiv A b hA)
  intro x
  change f (affine A b x) * _ = f (affine A b x) * ch u (affine A b x) * _
  rw [h, mul_assoc, mul_assoc, ch_sq, mul_one]

lemma realize (T : Change ι) :
    ∃ (A : Matrix ι ι Bit) (hA : A.det ≠ 0), freqChange A hA = T := by
  let M := T.toLinearMap.toMatrix'
  have he (x : Cube ι) : M *ᵥ x = T x := LinearMap.toMatrix'_mulVec _ _
  have hin : Function.Injective (M.mulVec) := by
    intro x y h
    exact T.injective ((he x).symm.trans (h.trans (he y)))
  have hM := isUnit_iff_ne_zero.mp ((isUnit_iff_isUnit_det M).mp (mulVec_injective_iff_isUnit.mp hin))
  refine ⟨Mᵀ, by simpa using hM, ?_⟩
  apply LinearEquiv.ext
  intro x
  change Mᵀᵀ *ᵥ x = T x
  rw [transpose_transpose, he]

theorem compress {f : Cube ι → ℝ} {d : ℕ} {J : Finset ι} (T : Change ι)
    (h : ∀ u, ft f u ≠ 0 → wt (T u) ≤ d ∧ sites (T u) ⊆ J) :
    ∃ A : Matrix ι ι Bit, A.det ≠ 0 ∧ DegreeLE (f ∘ affine A 0) d ∧ Uses (f ∘ affine A 0) J := by
  obtain ⟨A,hA,rfl⟩ := realize T
  have hall (v : Cube ι) (hv : ft (f ∘ affine A 0) v ≠ 0) : wt v ≤ d ∧ sites v ⊆ J := by
    obtain ⟨u,rfl⟩ := (freqChange A hA).surjective v
    rw [change_coeff] at hv
    exact h _ (left_ne_zero_of_mul hv)
  exact ⟨A,hA,fun v hv => (hall v hv).1, uses_of_sites fun v hv => (hall v hv).2⟩

lemma lower_of_freq {f : Cube ι → ℝ} {d : ℕ} (h : ∀ T : Change ι, ∃ u, ft f u ≠ 0 ∧ d ≤ wt (T u))
    (A : Matrix ι ι Bit) (hA : A.det ≠ 0) (b : Cube ι) :
    ∃ v, ft (f ∘ affine A b) v ≠ 0 ∧ d ≤ wt v := by
  obtain ⟨u,hu,hw⟩ := h (freqChange A hA)
  exact ⟨_, by rw [change_coeff]; exact mul_ne_zero hu (ch_ne _ _), hw⟩

/-- Every affine copy of an m-dimensional binary space meets weight ≥ m. -/
lemma heavy_translate (F : Cube κ →ₗ[Bit] Cube ι) (hF : Function.Injective F)
    (x : Cube ι) (J : Finset ι) (hs : ∀ a, sites (F a) ⊆ J) :
    ∃ a, Fintype.card κ ≤ (sites (x+F a) ∩ J).card := by
  obtain ⟨a,_,ha⟩ := exists_max_image univ (fun a => (sites (x+F a) ∩ J).card) univ_nonempty
  let D := sites (x+F a) ∩ J
  let g (b : Cube κ) : Cube D := fun i => F b i
  have hg : Function.Injective g := by
    intro b c hbc
    by_contra hn
    let t := b+c
    have ht : F t ≠ 0 := by
      intro h
      exact hn ((add_zero_iff b c).mp (hF (h.trans (map_zero F).symm)))
    have hzero (i : ι) (hi : i ∈ D) : F t i = 0 := by
      have he : F b i = F c i := congrFun hbc ⟨i,hi⟩
      simp [t, he]
    have hsub : D ⊂ sites (x+F (a+t)) ∩ J := by
      constructor
      · intro i hi
        obtain ⟨hx,hj⟩ := mem_inter.mp hi
        exact mem_inter.mpr ⟨by simpa [hzero i hi] using (mem_sites.mp hx),hj⟩
      · intro h
        obtain ⟨i,hi⟩ := Function.ne_iff.mp ht
        have hj := hs t (mem_sites.mpr hi)
        have hni : i ∉ D := fun hh => hi (hzero _ hh)
        have hx : (x+F a) i = 0 := by
          by_contra h'
          exact hni (mem_inter.mpr ⟨mem_sites.mpr h',hj⟩)
        apply hni
        apply h
        refine mem_inter.mpr ⟨mem_sites.mpr ?_,hj⟩
        rw [map_add, ← add_assoc, Pi.add_apply, hx, zero_add]
        exact hi
    exact (card_lt_card hsub).not_ge (ha (a+t) (mem_univ _))
  have hcard := Fintype.card_le_of_injective g hg
  simp only [Cube, Fintype.card_fun, ZMod.card, Fintype.card_coe] at hcard
  exact ⟨a, (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hcard⟩

#print axioms change_coeff
#print axioms heavy_translate

end
end Affine.Band
